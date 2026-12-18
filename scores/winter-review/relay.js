// Release redirects do not provide a general CORS endpoint. This frame has an
// opaque origin and never receives a decryption key, a password, or a title.
(() => {
  'use strict';
  const parentOrigin='https://taitai2025.github.io';
  const prefix='https://github.com/Taitai2025/taitai2025.github.io/releases/download/winter-room-20261218-r11-';
  const hex=s=>typeof s==='string'&&/^[0-9a-f]{32}$/.test(s);
  let q,done=false;
  const finish=(payload=null)=>{
    if (!q||done) return;
    done=true;
    window.parent.postMessage({type:'record',ticket:q.ticket,id:q.id,payload},parentOrigin,payload?[payload]:[]);
  };
  Object.defineProperty(window,'xr',{value:(id,b64)=>{
    if (done||!q) return;
    if(id!==q.id||typeof b64!=='string'||b64.length!==Math.ceil((q.bytes+28)/3)*4)return finish();
    try{
      let binary=atob(b64);
      if(binary.length!==q.bytes+28) return finish();
      const a=new Uint8Array(binary.length);
      for(let i=0;i<a.length;i++)a[i]=binary.charCodeAt(i);
      finish(a.buffer);
    }catch{finish()}
  },writable:false,configurable:false});
  window.addEventListener('message',e=>{
    if(q||window.parent===window||e.source!==window.parent||e.origin!==parentOrigin)return;
    const m=e.data;
    if(!m||m.type!=='part'||!hex(m.ticket)||!hex(m.id)||!Number.isSafeInteger(m.bytes)||m.bytes<=0||m.bytes>12582912||!['a','b','c','d','e','f'].includes(m.group))return;
    q=m;
    const script=document.createElement('script');
    script.referrerPolicy='no-referrer';
    script.onload=script.onerror=()=>finish();
    script.src=prefix+q.group+'/'+q.id+'.js';
    document.head.appendChild(script);
  });
})();
