// All decoded material belongs to one page session. Storage receives only
// authenticated encrypted strings. Release loaders never see the catalogue.
const te=new TextEncoder(),td=new TextDecoder('utf-8',{fatal:true});
export const bytes=s=>{
  const raw=atob(s),a=new Uint8Array(raw.length);
  for(let i=0;i<raw.length;i++)a[i]=raw.charCodeAt(i);
  return a;
};
const b64=a=>{
  let s='';
  for(let i=0;i<a.length;i+=24576)s+=String.fromCharCode(...a.subarray(i,i+24576));
  return btoa(s).replaceAll('+','-').replaceAll('/','_').replace(/=+$/g,'');
};
const from64=s=>bytes(s.replaceAll('-','+').replaceAll('_','/'));
const aes=(key,cap=['decrypt'])=>crypto.subtle.importKey('raw',key,{name:'AES-GCM'},false,cap);
const params=(iv,label)=>({name:'AES-GCM',iv,additionalData:te.encode('winter-room/r11/'+label),tagLength:128});
export const uid=()=>Array.from(crypto.getRandomValues(new Uint8Array(16)),b=>b.toString(16).padStart(2,'0')).join('');
export async function unlock(password){
  if(!window.isSecureContext||!window.crypto?.subtle)throw Error('请在新版浏览器中使用 HTTPS 地址打开。');
  const control=new AbortController();
  const timer=setTimeout(()=>control.abort(),35000);
  let b;
  try{
    const r=await fetch('./room.bin?v=20261218w11',{signal:control.signal,cache:'no-cache',credentials:'omit',referrerPolicy:'no-referrer'});
    if(!r.ok)throw Error();
    b=new Uint8Array(await r.arrayBuffer());
    if(b.length<64||b.length>8000000)throw Error();
  }catch{throw Error('暂时无法获取加密目录，请检查网络后再试。')}
  finally{clearTimeout(timer)}
  const secret=te.encode(password);
  const material=await crypto.subtle.importKey('raw',secret,'PBKDF2',false,['deriveKey']);
  secret.fill(0);
  const key=await crypto.subtle.deriveKey({name:'PBKDF2',hash:'SHA-256',salt:b.subarray(0,16),iterations:1200000},material,{name:'AES-GCM',length:256},false,['decrypt']);
  let clear;
  try{clear=await crypto.subtle.decrypt(params(b.subarray(16,28),'catalog'),key,b.subarray(28))}
  catch{throw Error('口令不符或目录校验失败，请核对大小写。')}
  const room=JSON.parse(td.decode(clear));
  new Uint8Array(clear).fill(0);
  if(room.v!==1||!room.rows?.length)throw Error('目录版本已变更，请重新加载页面。');
  room.draft=await aes(bytes(room.draft),['decrypt','encrypt']);
  return room;
}
function receive(group,id,n,signal){
  return new Promise((resolve,reject)=>{
    if(signal.aborted)return reject(new DOMException('Aborted','AbortError'));
    const frame=document.createElement('iframe'),ticket=uid();
    let complete=false;
    frame.sandbox='allow-scripts';frame.hidden=true;
    frame.setAttribute('aria-hidden','true');frame.title='密文载入';
    frame.referrerPolicy='no-referrer';
    frame.src='./relay.html?v=20261218w11';
    function finish(err,data){
      if(complete)return;
      complete=true;clearTimeout(clock);
      window.removeEventListener('message',listen);signal.removeEventListener('abort',cancel);
      frame.onload=frame.onerror=null;frame.remove();
      if(err)reject(err);else resolve(data);
    }
    function listen(e){
      if(e.origin!=='null'||e.source!==frame.contentWindow)return;
      const p=e.data;
      if(!p||p.type!=='record'||p.ticket!==ticket||p.id!==id)return;
      if(!(p.payload instanceof ArrayBuffer)||p.payload.byteLength!==n+28)return finish(Error('网络未返回完整的加密片段'));
      finish(null,new Uint8Array(p.payload));
    }
    function cancel(){finish(new DOMException('Aborted','AbortError'))}
    function start(){frame.contentWindow.postMessage({type:'part',ticket,group,id,bytes:n},'*')}
    const clock=setTimeout(()=>finish(Error('片段载入超时')),50000);
    signal.addEventListener('abort',cancel,{once:true});
    window.addEventListener('message',listen);
    frame.onload=start;frame.onerror=()=>finish(Error('无法连接到附件服务'));
    document.body.append(frame);
  });
}
export async function read(ref,signal,onRetry){
  const [group,id,secret,n]=ref;
  if(!/^[a-f]$/.test(group)||!/^[a-f0-9]{32}$/.test(id)||!Number.isSafeInteger(n)||n<1||n>12582912)throw Error('片段记录无效');
  const key=await aes(bytes(secret));
  for(let i=0;i<3;i++){
    let chunk;
    try{chunk=await receive(group,id,n,signal)}
    catch(e){
      if(signal.aborted||i===2)throw e;
      if(onRetry)onRetry(i+1);
      await new Promise(r=>setTimeout(r,(i+1)*850));continue;
    }
    if(signal.aborted)throw new DOMException('Aborted','AbortError');
    try{
      const r=await crypto.subtle.decrypt(params(chunk.subarray(0,12),id),key,chunk.subarray(12));
      if(r.byteLength!==n)throw Error();
      if(ref.length===4)return new Uint8Array(r);
      const [, , , ,off,take]=ref;
      if(ref.length!==6||![off,take].every(Number.isSafeInteger)||off<0||take<=0||off+take>n)throw Error();
      return new Uint8Array(r,off,take);
    }catch{throw Error('加密片段校验失败，已停止读取')}
  }
}
async function transform(data,encode){
  const stream=new Blob([data]).stream().pipeThrough(encode?new CompressionStream('deflate'):new DecompressionStream('deflate'));
  const reader=stream.getReader();let all=[],length=0;
  while(true){
    const {value,done}=await reader.read();if(done)break;
    length+=value.length;
    if(length>3200000){await reader.cancel();throw Error('文件过大')}
    all.push(value);
  }
  return new Uint8Array(await new Blob(all).arrayBuffer());
}
export async function seal(key,purpose,data,portable=false){
  const iv=crypto.getRandomValues(new Uint8Array(12));
  let body=te.encode(JSON.stringify(data));
  if(body.length>3200000)throw Error('记录量过大，请先单独保存回执');
  let flag=0;
  if(portable&&'CompressionStream' in window&&'DecompressionStream' in window&&body.length>160){
    const c=await transform(body,true);
    if(c.length<body.length){body=c;flag=1}
  }
  const cipher=new Uint8Array(await crypto.subtle.encrypt(params(iv,purpose+'/'+flag),key,body));
  const out=new Uint8Array(13+cipher.length);out[0]=flag;out.set(iv,1);out.set(cipher,13);
  return 'R1.'+b64(out);
}
export async function openBox(key,purpose,record){
  if(typeof record!=='string'||record.length>4500000||!/^R1\.[A-Za-z0-9_-]+$/.test(record))throw Error('格式不符');
  const b=from64(record.slice(3)),flag=b[0];
  if(flag>1||b.length<30)throw Error('格式不符');
  let out=new Uint8Array(await crypto.subtle.decrypt(params(b.subarray(1,13),purpose+'/'+flag),key,b.subarray(13)));
  if(flag)out=await transform(out,false);
  return JSON.parse(td.decode(out));
}
