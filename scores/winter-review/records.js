import L from './ledger.js?v=20261218w11';
import {uid,seal,openBox} from './vault.js?v=20261218w11';
const KEY='winter-room/20261218/v11';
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
  // Keep the shared inbox independent of personal history. A second open link
  // may point at a different programme in the same encrypted personal draft.
  const ownLock=fn=>navigator.locks?.request?navigator.locks.request(KEY,fn):fn();
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const snapshot=()=>({me:clean(state.me,rows),progress:clone(state.progress),history:clone(state.history)});
  let previous=snapshot(),detached=false,contention=false;
  state.contended=()=>contention;
  function detachedDraft(message){
    live=false;contention=false;
    if(!detached){detached=true;state.me.id=uid();state.me.at=Date.now()}
    state.separate=true;
    display(message||'其他标签页已清空记录或更换填写人。本页不会覆盖它。请导出独立回执并告知负责人核对署名，避免重复计票。',true);
  }
  function combine(raw,remote){
    const mine=clean(state.me,rows),base=previous.me,peer=clean(remote.me,rows);
    if(!raw||mine.id!==base.id||(last&&peer.id!==base.id))return false;
    if(mine.name!==peer.name&&mine.name&&peer.name&&mine.name!==base.name&&peer.name!==base.name)return false;
    const conflicts=new Set();
    const liveEdit=!eq(mine.items,base.items)||mine.name!==base.name;
    const changed=mine.name!==peer.name||!eq(mine.items,peer.items);
    const together={id:peer.id,at:liveEdit?Math.max(Date.now(),mine.at,peer.at+1):peer.at,
        name:mine.name!==base.name?mine.name:peer.name,items:{}};
    for(const [i] of rows){
      const was=base.items[i]||empty(),a=mine.items[i]||empty(),b=peer.items[i]||empty();
      const votes=a.votes.map((v,j)=>{
        if(v===was.votes[j])return b.votes[j];
        if(v!==b.votes[j]&&b.votes[j]!==was.votes[j])conflicts.add(i+' '+roles[j]);
        return v;
      });
      const dict=p=>new Map(p.notes.map(n=>[n.id,n]));
      const [old,local,other]=[was,a,b].map(dict);
      const notes=[];
      for(const id of new Set([...old.keys(),...local.keys(),...other.keys()])){
        const o=old.get(id),x=local.get(id),y=other.get(id);
        if(eq(o,x)){if(y)notes.push(y);continue}
        if(eq(o,y)||eq(x,y)){if(x)notes.push(x);continue}
        // Concurrent edits to a note retain both versions for manual review.
        conflicts.add(i+' 意见');
        if(y)notes.push(y);
        if(x)notes.push(y?{...x,id:uid()}:x);
      }
      if(votes.some(Boolean)||notes.length)together.items[i]={votes,notes:notes.sort((x,y)=>x.time-y.time)};
    }
    state.me=clean(together,rows);
    for(const [i,r] of rows){
      const x=state.progress[i],y=remote.progress?.[i],o=previous.progress[i];
      if(x===o&&y!==o){
        if(Number.isFinite(y)&&y>=0&&y<r.duration)state.progress[i]=y;
        else delete state.progress[i];
      }
      const a=state.history[i],b=remote.history?.[i],baseRow=previous.history[i];
      if(eq(baseRow,b)||eq(a,b))continue;
      if(!a&&baseRow)continue;
      // Preserve the active player clock's reference. Joining intervals must
      // never manufacture a longest continuous play across different tabs.
      const end=L.duration(r.frames),here=L.restore(a,end),there=L.restore(b,end);
      if(a&&!eq(a,baseRow)&&b){
        for(const [s,e] of here.ranges)L.include(there.ranges,s,e);
        if(L.span(here.longest)>L.span(there.longest))there.longest=here.longest.slice();
        there.profiles=[...new Set([...(there.profiles||[]),...(here.profiles||[])])];
        if(here.quality){
          const q=there.quality=there.quality||{total:0,dropped:0};
          for(const prop of ['total','dropped'])q[prop]+=Math.max(0,here.quality[prop]-(baseRow?.quality?.[prop]||0));
          q.dropped=Math.min(q.dropped,q.total);
        }
      }
      if(a){delete a.profiles;Object.assign(a,there)}
      else if(b)state.history[i]=there;
    }
    last=raw;previous={me:peer,progress:remote.progress||{},history:remote.history||{}};
    if(changed||conflicts.size){
      const detail=conflicts.size?'多页同时修改了 '+[...conflicts].join('、')+'。同一选项保留最后一次保存，意见有分歧时保留可见版本。请复核。':'本浏览器的其他标签页也在填写。已合并选择与意见，请在交回前核对全部节目。';
      state.onShared?.(detail);
    }
    return true;
  }
  function transact(refreshOnly=false){
    if(!live||!enabled)return pending;
    const run=refreshOnly?seq:++seq;
    pending=pending.then(()=>ownLock(async()=>{
      if(!live||!enabled||run!==seq)return;
      for(let n=0;n<14;n++){
        if(n>0)await new Promise(go=>setTimeout(go,Math.min(n*19,180)+Math.random()*30));
        if(!live||!enabled||run!==seq)return;
        const raw=localStorage.getItem(KEY);
        if(raw!==last){
          const remote=raw?await openBox(key,'local',raw):null;
          if(!live||!enabled||run!==seq)return;
          if(localStorage.getItem(KEY)!==raw)continue;
          if(!remote||!combine(raw,remote)){detachedDraft();return}
        }
        if(refreshOnly)return;
        const data=snapshot();
        const body=await seal(key,'local',data);
        if(!live||!enabled||run!==seq)return;
        if(localStorage.getItem(KEY)!==raw)continue;
        localStorage.setItem(KEY,body);last=body;previous=data;
        if(localStorage.getItem(KEY)!==body)continue;
        contention=false;display('已加密保存在本机');return;
      }
      // Heavy contention is not a second reviewer. Preserve the original ID.
      contention=true;
      display('其他窗口正在频繁更新，此页尚未保存。请暂停其他窗口，核对选择后重新下载回执。',true);
    })).catch(()=>{
      detachedDraft('本机保存失败。请先下载本页独立回执，并提醒负责人按姓名核对旧回执，避免重复计票。');
    });
    return pending;
  }
  state.save=(change=true)=>{
    if(change)state.me.at=Math.max(Date.now(),state.me.at+1);
    if(change&&live&&enabled)display('正在保存…');
    return transact(false);
  };
  window.addEventListener('storage',e=>{
    if(e.key===KEY||e.key===null)transact(true);
  });
  state.toggle=async yes=>{
    if(!live)return false;
    await pending;
    if(!live)return false;
    if(!yes){
      return ownLock(()=>{
        if(localStorage.getItem(KEY)!==last)return false;
        localStorage.removeItem(KEY);last=null;enabled=false;seq++;
        previous=snapshot();display('我的记录仅保留到本页关闭');return true;
      });
    }
    if(localStorage.getItem(KEY)!==last){detachedDraft();return false}
    enabled=true;await state.save(false);return live;
  };
  state.refreshPersonal=async()=>{
    await transact(true);
    await pending;
  };
  state.prepareReply=async()=>{
    if(contention)await transact(false);
    await state.refreshPersonal();
    if(contention)throw Error('请稍后重试');
    if(!count(state.me))throw Error('回执为空');
    return clean(state.me,rows);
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
  const fits=list=>list.length<=5000&&new TextEncoder().encode(JSON.stringify(list)).byteLength<=3200000;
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
          if(!fits(next))throw Error('收件过多');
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
    const next=merge(state.inbox,job);
    if(!fits(next)){
      signal('本批超出容量，未加入。请备份原收件，另用断网收件台或新浏览器分批汇总，保留原始回执。');
      return Promise.resolve(false);
    }
    edits.push(job);
    state.inbox=next;
    signal('正在加密保存…');
    return syncCollection();
  };
  state.inboxReady=ready;
  state.inboxDirty=()=>edits.length>0;
  state.exportCollection=async()=>{
    if(!state.inbox.length)throw Error('没有收到的回执');
    const list=state.inbox.map(r=>clean(r,rows));
    if(!fits(list))throw Error('请分批备份');
    const encrypted=await seal(key,'backup',list,true);
    const verified=await readCollection(encrypted,'backup');
    if(JSON.stringify(verified)!==JSON.stringify(list))throw Error('回读失败');
    return 'B1.'+encrypted;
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
  state.flush=async()=>{
    let personal,received;
    do{
      personal=pending;received=queue;await Promise.all([personal,received]);
    }while(personal!==pending||received!==queue);
  };
  state.keeping=()=>enabled;
  state.canSave=()=>live&&!state.contended();
  state.receipt=async()=>seal(key,'reply',await state.prepareReply(),true);
  state.read=async s=>{
    const raw=s.trim().replace(/[\r\n]/g,'').replace(/^https:\/\/taitai2025\.github\.io\/scores\/winter-review\/(?:index\.html)?#r=/,'');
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
 const out=['冬之韵 · R11 · 个人意见明文留档（无法导入）',r.name.trim()||'未署名'];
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
