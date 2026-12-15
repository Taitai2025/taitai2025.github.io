import {uid,seal,openBox} from './vault.js?v=20261216r1';
const KEY='concert-room/20261216/v1';
export const roles=['封面','片头','片尾'];
export const categories=['混音与音色','声画同步','演奏与修复','机位与剪辑','选稿与设计','曲名与署名','其他'];
const idOK=x=>typeof x==='string'&&/^[a-f0-9]{32}$/.test(x);
const plain=(s,n)=>typeof s==='string'?s.replace(/[\u0000-\u0008\u000b-\u001f\u007f]/g,'').slice(0,n):'';
export const fresh=()=>({id:uid(),name:'',at:Date.now(),items:{}});
export const empty=()=>({votes:['','',''],notes:[]});
export const count=r=>Object.values(r.items).reduce((a,p)=>a+p.votes.filter(Boolean).length+p.notes.length,0);
export function clean(x,rows){
  if(!x||!idOK(x.id)||!Number.isSafeInteger(x.at)||!x.items||Array.isArray(x.items)||typeof x.items!=='object')throw Error('无效回执');
  const r={id:x.id,name:plain(x.name,36),at:x.at,items:{}};
  if(!Number.isFinite(new Date(x.at).getTime()))throw Error('日期无效');
  for(const [i,p] of Object.entries(x.items)){
    const row=rows.get(i);
    if(!row||!p||!Array.isArray(p.votes)||p.votes.length!==3||!Array.isArray(p.notes)||p.notes.length>2000)throw Error('回执与当前节目不匹配');
    const votes=p.votes.map((c,j)=>{
      if(c===''||row.parts[j].some(x=>x.code===c))return c;
      throw Error('选项已变更');
    });
    const notes=p.notes.map(n=>{
      if(!idOK(n?.id)||!categories.includes(n.category)||!Number.isFinite(n.time)||n.time<0||n.time>row.duration+.5||!plain(n.text,1000).trim())throw Error('批注无效');
      const source=['WAV','4K','1080p','540p','选稿','视频'].includes(n.source)?n.source:'';
      return {id:n.id,time:n.time,text:plain(n.text,1000),category:n.category,source};
    });
    if(notes.length||votes.some(Boolean))r.items[i]={votes,notes};
  }
  return r;
}
export async function storeFor(room,rows,display){
  const key=room.draft;
  let enabled=true,live=true,last=null,pending=Promise.resolve(),seq=0;
  const state={me:fresh(),inbox:[],progress:{},history:{}};
  try{
    last=localStorage.getItem(KEY);
    if(last){
      const p=await openBox(key,'local',last);
      state.me=clean(p.me,rows);state.history=p.history||{};
      // Collected replies have their own independently encrypted storage.
      for(const [i,t] of Object.entries(p.progress||{}))if(rows.has(i)&&Number.isFinite(t)&&t>0&&t<rows.get(i).duration)state.progress[i]=t;
    }
    display(last?'本机记录已解密':'仅存本机');
  }catch{
    live=false;display('本机记录不可用，请导出回执',true);
  }
  state.save=(change=true)=>{
    if(change)state.me.at=Date.now();
    if(!live||!enabled)return pending;
    const run=++seq;
    if(change)display('正在保存…');
    pending=pending.then(async()=>{
      if(!live||run!==seq)return;
      const body=await seal(key,'local',{me:state.me,progress:state.progress,history:state.history});
      if(!live||run!==seq)return;
      if(localStorage.getItem(KEY)!==last){
        live=false;display('另一窗口已修改记录，请先导出本页回执',true);return;
      }
      localStorage.setItem(KEY,body);last=body;
      display('已加密保存在本机');
    }).catch(()=>{live=false;display('未能保存，请及时导出回执',true)});
    return pending;
  };
  state.toggle=async yes=>{
    if(!live)return false;
    await pending;
    if(!live)return false;
    if(!yes){
      if(localStorage.getItem(KEY)!==last)return false;
      localStorage.removeItem(KEY);last=null;enabled=false;seq++;
      display('我的记录仅保留到本页关闭');return true;
    }
    enabled=true;await state.save(false);return live;
  };
  // Personal playback records can be switched off without removing collected replies.
  const inboxKey=KEY+'/collection';
  let queue=Promise.resolve(),edits=[],unreadable=false;
  const locked=fn=>navigator.locks?.request?navigator.locks.request(inboxKey,fn):fn();
  function merge(input,job){
    const list=input.slice();
    for(const r of job.remove||[]){
      const ix=list.findIndex(t=>t.id===r.id&&t.at===r.at);
      if(ix!==-1)list.splice(ix,1);
    }
    for(const r of job.add||[]){
      const ix=list.findIndex(t=>t.id===r.id);
      if(ix<0)list.push(r);
      else if(list[ix].at<r.at)list[ix]=r;
    }
    return list;
  }
  const ready=()=>!unreadable&&!edits.length;
  function signal(text){
    state.inboxMessage=text;
    if(state.inboxChanged)state.inboxChanged();
  }
  async function readCollection(record,purpose){
    if(!record)return [];
    const a=await openBox(key,purpose,record);
    if(!Array.isArray(a)||a.length>5000)throw Error('超出可用范围');
    const list=a.map(r=>clean(r,rows));
    if(list.some(r=>!count(r)))throw Error('空白回执');
    return merge([],{add:list});
  }
  function syncCollection(){
    queue=queue.then(()=>locked(async()=>{
      for(let n=0;n<4;n++){
        const raw=localStorage.getItem(inboxKey);
        const list=await readCollection(raw,'collection');
        const take=edits.slice(),next=take.reduce(merge,list);
        let result=raw;
        if(take.length){
          if(next.length>5000)throw Error('收件过多');
          result=next.length?await seal(key,'collection',next,true):null;
        }
        // Fallback for browsers without Web Locks. Never knowingly overwrite a later collection.
        if(localStorage.getItem(inboxKey)!==raw)continue;
        if(take.length){
          if(result)localStorage.setItem(inboxKey,result);
          else localStorage.removeItem(inboxKey);
          if(localStorage.getItem(inboxKey)!==result)continue;
          edits.splice(0,take.length);
        }
        unreadable=false;
        state.inbox=edits.reduce(merge,next);
        signal(edits.length?'正在加密保存…':next.length?'已在此浏览器加密保存 '+next.length+' 份。换设备前请先备份。':'');
        return ready();
      }
      throw Error('收件变更过于频繁');
    })).catch(()=>{
      unreadable=true;
      signal('收件未能在本机保存或读取。请先备份当前可见的回执，保留原始文件与链接，换到同一个可用浏览器重新导入。');
      return false;
    });
    return queue;
  }
  state.editInbox=job=>{
    edits.push(job);
    state.inbox=merge(state.inbox,job);
    signal('正在加密保存…');
    return syncCollection();
  };
  state.inboxReady=ready;
  state.inboxDirty=()=>edits.length>0;
  state.exportCollection=async()=>{
    if(!state.inbox.length)throw Error('没有收到的回执');
    return 'B1.'+await seal(key,'backup',state.inbox.map(r=>clean(r,rows)),true);
  };
  state.readFile=async s=>{
    const raw=s.trim();
    if(raw.startsWith('B1.')){
      const list=await readCollection(raw.slice(3),'backup');
      if(!list.length)throw Error('没有收到的回执');
      return list;
    }
    return [await state.read(raw)];
  };
  await syncCollection();
  window.addEventListener('storage',e=>{
    if(e.key===inboxKey||e.key===null)syncCollection();
  });
  state.flush=()=>Promise.all([pending,queue]);
  state.canSave=()=>live;
  state.receipt=()=>seal(key,'reply',clean(state.me,rows),true);
  state.read=async s=>{
    const raw=s.trim().replace(/^https:\/\/taitai2025\.github\.io\/scores\/review\/#r=/,'').replace(/[\r\n]/g,'');
    if(raw.length>4500000)throw Error('请拆分回执');
    const value=clean(await openBox(key,'reply',raw),rows);
    if(count(value)<1)throw Error('空白回执');
    return value;
  };
  return state;
}
export function describe(p,row){
 return p.votes.map((c,j)=>{
  const opt=row.parts[j].find(x=>x.code===c);
  return roles[j]+' '+(opt?c+' · '+opt.style:'未选');
 }).join('　');
}
export function asText(r,rows,clock){
 const out=['独奏音乐会 · 选稿与审片回执',r.name.trim()||'未署名'];
 for(const [i,row] of rows){
   const t=r.items[i];if(!t||!t.notes.length&&!t.votes.some(Boolean))continue;
   out.push('','【'+i+' '+row.title+'】');
   if(t.votes.some(Boolean))out.push(describe(t,row));
   for(const n of t.notes)out.push((n.source==='选稿'?'选稿':clock(n.time,true)+(n.source?' · '+n.source:''))+'　'+n.category+'　'+n.text);
 }
 return out.join('\n');
}
const cell=v=>{
  let s=String(v??'');
  if(/^[\s\uFEFF]*[=+\-@＝＋－＠]/.test(s)||/^[\t\r\n]/.test(s))s="'"+s;
  return '"'+s.replaceAll('"','""')+'"';
};
export function report(inbox,rows,clock){
 const data=[['回执编号','署名','填写时间','节目编号','节目','封面','片头','片尾','时间码','类别','意见','来源','精确秒数']];
 for(const r of inbox){
  for(const [i,row] of rows){
   const t=r.items[i];if(!t||(!t.notes.length&&!t.votes.some(Boolean)))continue;
   const prefix=[r.id,r.name||'未署名',new Date(r.at).toLocaleString('zh-CN'),i,row.title];
   // A selection is counted once per receipt, even when that listener made multiple notes.
   if(t.votes.some(Boolean))data.push([...prefix,...t.votes,'','选稿','','选稿','']);
   for(const n of t.notes)data.push([...prefix,'','','',n.source==='选稿'?'':clock(n.time,true),n.category,n.text,n.source||'',n.source==='选稿'?'':n.time.toFixed(6)]);
  }
 }
 return '\uFEFF'+data.map(r=>r.map(cell).join(',')).join('\r\n');
}
