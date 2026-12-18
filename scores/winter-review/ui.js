export const $=id=>document.getElementById(id);
export function el(tag,txt,cls){
 const node=document.createElement(tag);
 if(txt!=null)node.textContent=txt;
 if(cls)node.className=cls;
 return node;
}
export function btn(txt,cls,fn){
 const b=el('button',txt,cls);
 b.type='button';b.addEventListener('click',fn);return b;
}
export function time(t,precise=false){
 const total=Math.max(0,Math.round((Number(t)||0)*1000));
 const pair=n=>String(Math.floor(n)).padStart(2,'0');
 return (total>=3600000?pair(total/3600000)+':':'')+pair(total/60000%60)+':'+pair(total/1000%60)+(precise?'.'+String(total%1000).padStart(3,'0'):'');
}
let toastTimer;
export function toast(s){
 const t=$('toast');
 if(document.querySelector('dialog[open]'))document.querySelector('dialog[open]').append(t);else document.body.append(t);
 t.textContent=s;t.hidden=false;
 clearTimeout(toastTimer);toastTimer=setTimeout(()=>{t.hidden=true;document.body.append(t)},3600);
}
export function modal(title,fields,buttons,focus){
 const m=$('modal');
 if(m.open)m.close();
 $('modalTitle').textContent=title;
 $('fields').replaceChildren(...fields);
 $('modalButtons').replaceChildren(...buttons);
 m.showModal();
 (focus||buttons[0]||$('dismiss')).focus();
}
export const close=()=>{if($('modal').open)$('modal').close()};
$('dismiss').onclick=close;
export function confirmAction(title,copy,go,label='确认'){
 modal(title,[el('p',copy)],[btn('取消','soft',close),btn(label,'primary',()=>{close();go()})]);
}
export async function copy(s,msg){
 try{await navigator.clipboard.writeText(s);toast(msg)}
 catch{
  const field=el('textarea');field.value=s;field.readOnly=true;
  modal('请手动复制',[el('p','浏览器限制了自动复制，请复制下方全部内容。'),field],[btn('完成','primary',close)],field);
  field.select();
 }
}
export function download(name,text,mime='text/plain;charset=utf-8'){
 const url=URL.createObjectURL(new Blob([text],{type:mime}));
 const a=el('a');a.href=url;a.download=name;
 document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),60000);
}
export function label(s,input){
 const l=el('label',s);l.append(input);return l;
}
export function options(select,pairs){
 select.replaceChildren(...pairs.map(([v,s])=>{let o=el('option',s);o.value=v;return o}));
}
export function guide(){
 modal('使用说明',[
  el('p','审片时点章节可跳转。点「记意见」或按 M 会暂停播放并填好时间。启用「循环本章」可反复核对一段。'),
  el('p','选稿可按封面、片头、片尾自由搭配。点图片进入大图，切换并排对比或点「看原图」。编号在同一节目、同一类图中有效。'),
  el('p','完成后打开「回执」，把链接或文件私发给剪辑负责人。接收者用相同口令打开链接并确认导入，或在「收到的」里选文件。多人意见可合并导出。'),
  el('p','没有自动上传意见。持有口令和回执的人能阅读内容。清理浏览器数据会移除本机草稿。共用设备请先交回并清空自己的记录，再锁定。收到的回执单独保存，负责人请在个人设备汇总。交给他人前请先备份、核对再清空收件。'),
  el('p','视频是网络审片版，各画质保留成片音轨。可选 1080p 或 540p。无损试听从当前画面对应的乐句开始，意见和回看统一使用影片时间。若片段载入慢，请切换到流畅画质，或复制链接在系统浏览器中打开。网络需能访问 GitHub 的附件服务。','help')
 ],[btn('知道了','primary',close)]);
}
