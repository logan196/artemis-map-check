/* Artemis Map Check client. Reads precomputed coordinates, scores and expression from assets/data.js.
   Only distances from the stored 50-PC coordinates, centroids and rank histograms are computed in the browser. */
(function(){
'use strict';
const M=['AnchorMap','t-SNE','UMAP','PaCMAP','PHATE','PCA'];
const DS={pbmc:{name:'PBMC 3k',long:'PBMC 3k: 2,638 human blood cells, 8 cell types'},paul:{name:'Paul 2015',long:'Paul 2015: 2,730 mouse myeloid progenitors, 19 clusters'}};
const RM=window.matchMedia&&matchMedia('(prefers-reduced-motion: reduce)').matches;
const $=s=>document.querySelector(s), $$=s=>Array.from(document.querySelectorAll(s));
let cur='pbmc', D={}, state={sel:-1, grpStart:{}, gene:{}, grpOther:'UMAP', heroCol:'type'};
const cache={};

function b64(s){const b=atob(s);const u=new Uint8Array(b.length);for(let i=0;i<b.length;i++)u[i]=b.charCodeAt(i);return u;}
function load(ds){
  if(cache[ds]) return cache[ds];
  const d=JSON.parse(JSON.stringify(window.MAPCHECK[ds]));
  const q=new Int16Array(b64(d.pc).buffer); d.X=q; d.scale=d.pc_scale;
  d.exprArr={}; for(const g in d.expr) d.exprArr[g]=b64(d.expr[g]);
  // centroids in PC space and on each map
  const G=d.groups.length; d.cenX=[]; d.cen={};
  for(let g=0; g<G; g++){const c=new Float64Array(d.npc); let n=0; for(let i=0;i<d.n;i++) if(d.labels[i]===g){for(let k=0;k<d.npc;k++) c[k]+=d.X[i*d.npc+k]; n++;} for(let k=0;k<d.npc;k++) c[k]*=d.scale/n; d.cenX.push(c);}
  for(const m of M){d.cen[m]=[]; for(let g=0; g<G; g++){let x=0,y=0,n=0; for(let i=0;i<d.n;i++) if(d.labels[i]===g){x+=d.maps[m][i][0]; y+=d.maps[m][i][1]; n++;} d.cen[m].push([x/n,y/n]);}}
  d.DX=[]; for(let a=0;a<G;a++){d.DX.push([]); for(let b=0;b<G;b++){let s=0; for(let k=0;k<d.npc;k++){const t=d.cenX[a][k]-d.cenX[b][k]; s+=t*t;} d.DX[a].push(Math.sqrt(s));}}
  cache[ds]=d; return d;
}
function distFrom(d,i){const out=new Float32Array(d.n), np=d.npc, X=d.X; for(let j=0;j<d.n;j++){let s=0; for(let k=0;k<np;k++){const t=X[i*np+k]-X[j*np+k]; s+=t*t;} out[j]=Math.sqrt(s);} return out;}
// colour ramps
function lerp(a,b,t){return Math.round(a+(b-a)*t);}
function rampCol(stops,t){t=Math.max(0,Math.min(1,t)); const s=t*(stops.length-1); const i=Math.min(stops.length-2,Math.floor(s)); const f=s-i; const A=stops[i],B=stops[i+1]; return `rgb(${lerp(A[0],B[0],f)},${lerp(A[1],B[1],f)},${lerp(A[2],B[2],f)})`;}
const DIST=[[194,65,122],[227,154,91],[232,211,106],[111,181,138],[43,95,184]];
const EXPR=[[230,232,234],[241,183,207],[194,65,122],[94,20,64]];
function hex2rgb(h){return [parseInt(h.slice(1,3),16),parseInt(h.slice(3,5),16),parseInt(h.slice(5,7),16)];}

// ---------- canvas helpers ----------
function setup(cv){const r=cv.parentElement.getBoundingClientRect(); const dpr=Math.min(window.devicePixelRatio||1,2); cv.width=Math.max(1,Math.round(r.width*dpr)); cv.height=Math.max(1,Math.round(r.height*dpr)); const ctx=cv.getContext('2d'); ctx.setTransform(dpr,0,0,dpr,0,0); return {ctx,w:r.width,h:r.height};}
function qnt(a,q){const v=a.slice().sort((x,y)=>x-y); return v[Math.max(0,Math.min(v.length-1,Math.round(q*(v.length-1))))];}
function proj(pts,w,h,pad,robust){let x0=Infinity,x1=-Infinity,y0=Infinity,y1=-Infinity;
  if(robust){const xs=pts.map(p=>p[0]), ys=pts.map(p=>p[1]); x0=qnt(xs,.004); x1=qnt(xs,.996); y0=qnt(ys,.004); y1=qnt(ys,.996);}
  else for(const p of pts){if(p[0]<x0)x0=p[0]; if(p[0]>x1)x1=p[0]; if(p[1]<y0)y0=p[1]; if(p[1]>y1)y1=p[1];} const s=Math.min((w-2*pad)/(x1-x0||1),(h-2*pad)/(y1-y0||1)); const cx=(x0+x1)/2, cy=(y0+y1)/2; return {s, tx:p=>[w/2+(p[0]-cx)*s, h/2-(p[1]-cy)*s]};}
function dot(ctx,x,y,r,c,a){ctx.globalAlpha=a==null?1:a; ctx.fillStyle=c; ctx.beginPath(); ctx.arc(x,y,r,0,Math.PI*2); ctx.fill(); ctx.globalAlpha=1;}
function radius(n,w){return Math.max(1.3, Math.min(3.2, w/Math.sqrt(n)/7));}

// draw a 2-D map. colour mode: type | dist | gene | pos
const views={};
function drawMap(cv,d,m,mode,opt){
  opt=opt||{};
  const {ctx,w,h}=setup(cv); ctx.clearRect(0,0,w,h);
  const pts=d.maps[m]; const P=proj(pts,w,h,opt.pad||18); const xy=pts.map(P.tx); views[cv.id]={xy,m};
  const r=radius(d.n,w)*(opt.rs||1);
  const order=[]; for(let i=0;i<d.n;i++) order.push(i);
  if(mode==='gene'){const e=d.exprArr[opt.gene]; order.sort((a,b)=>e[a]-e[b]);}
  if(mode==='dist'){const dd=opt.dist; order.sort((a,b)=>dd[b]-dd[a]);}
  let dmaxSel=0; if(mode==='dist'&&opt.sel>=0){for(let i=0;i<d.n;i++) dmaxSel=Math.max(dmaxSel,opt.dist[i]);}
  for(const i of order){
    let c, a=0.85, rr=r;
    if(mode==='type'){c=d.colors[d.labels[i]];}
    else if(mode==='pos'){c=posColor(d,i);}
    else if(mode==='gene'){const v=d.exprArr[opt.gene][i]/255; c=rampCol(EXPR,v); a=v>0.02?0.95:0.55; rr=v>0.02?r*1.15:r*0.8;}
    else if(mode==='dist'){c=rampCol(DIST,opt.band[i]/5); a=0.9; if(anim.demo<1&&opt.sel>=0&&opt.dist[i]>anim.demo*dmaxSel*1.0001){c=d.colors[d.labels[i]]; a=0.35;}}
    dot(ctx,xy[i][0],xy[i][1],rr,c,a);
  }
  if(mode==='dist'&&opt.sel>=0){const p=xy[opt.sel]; ctx.lineWidth=2; ctx.strokeStyle='#0b1f2a'; ctx.beginPath(); ctx.arc(p[0],p[1],r*3.2,0,Math.PI*2); ctx.stroke(); ctx.strokeStyle='#fff'; ctx.lineWidth=1; ctx.beginPath(); ctx.arc(p[0],p[1],r*3.2+1.5,0,Math.PI*2); ctx.stroke();}
  if(opt.lines!=null){ const P2=insetP(P,d,w,h); if(P2!==P){ ctx.clearRect(0,0,w,h); for(const i of order){ dot(ctx,P2.tx(pts[i])[0],P2.tx(pts[i])[1],r,d.colors[d.labels[i]],0.85);} } drawLines(ctx,d,m,P2,xy,opt.lines,w);}
  return {xy,P};
}
let posRange={};
function posColor(d,i){const p=d.pca3[i]; const R=posRange[cur]; return `rgb(${Math.round(40+200*R.n[0](p[0]))},${Math.round(40+200*R.n[1](p[1]))},${Math.round(60+190*R.n[2](p[2]))})`;}
function setPosRange(d){const f=[];for(let k=0;k<3;k++){const v=d.pca3.map(p=>p[k]).sort((a,b)=>a-b); const lo=v[Math.floor(v.length*0.01)], hi=v[Math.floor(v.length*0.99)]; f.push(x=>Math.max(0,Math.min(1,(x-lo)/(hi-lo))));} posRange[cur]={n:f};}

// ---------- 3-D hero ----------
const rot={ax:-0.25, ay:0.6, drag:false, lx:0, ly:0, auto:!RM, t:0};
function draw3d(cv,d){
  const {ctx,w,h}=setup(cv); ctx.clearRect(0,0,w,h);
  const P=d.pca3; const ca=Math.cos(rot.ax),sa=Math.sin(rot.ax),cb=Math.cos(rot.ay),sb=Math.sin(rot.ay);
  const pr=P.map(p=>{const x=p[0]*cb+p[2]*sb; const z=-p[0]*sb+p[2]*cb; const y=p[1]*ca - z*sa; const zz=p[1]*sa + z*ca; return [x,y,zz];});
  const Pp=proj(pr,w,h,22,true); const idx=pr.map((_,i)=>i).sort((a,b)=>pr[a][2]-pr[b][2]);
  let z0=Infinity,z1=-Infinity; for(const p of pr){z0=Math.min(z0,p[2]); z1=Math.max(z1,p[2]);}
  const r=radius(d.n,w)*1.05;
  for(const i of idx){const q=Pp.tx(pr[i]); const dep=(pr[i][2]-z0)/(z1-z0||1); const c=state.heroCol==='type'?d.colors[d.labels[i]]:posColor(d,i); dot(ctx,q[0],q[1],r*(0.7+0.5*dep),c,0.35+0.6*dep);}
}
function animate3d(){ if(rot.auto&&!rot.drag){rot.ay+=0.0035; const cv=$('#hero3d'); if(cv&&D.n) draw3d(cv,D);} requestAnimationFrame(animate3d);}

// ---------- panels ----------
function panel(id,title,me,capId,click){return `<div class="pnl${me?' me':''}"><div class="cv${click?' click':''}"><span class="ptitle">${title}</span><canvas id="${id}" aria-label="${title} map"></canvas></div><div class="pcap" id="${capId}"></div></div>`;}
function fmt(x,k){return (Math.round(x*Math.pow(10,k||2))/Math.pow(10,k||2)).toFixed(k==null?2:k);}

// ---------- dataset switching ----------
function dsButtons(){
  $$('[data-role=ds]').forEach(el=>{el.innerHTML=Object.keys(DS).map(k=>`<button type="button" data-ds="${k}" aria-pressed="${k===cur}">${DS[k].name}</button>`).join('');
    el.querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>setDs(b.dataset.ds)));});
}
function setDs(ds){cur=ds; D=load(ds); state.sel=-1; setPosRange(D); dsButtons(); buildDynamic(); renderAll();}

function buildDynamic(){
  // hero
  $('#heroTrio').innerHTML=`<div class="pnl"><div class="cv"><span class="ptitle">The data, first 3 PCs</span><canvas id="hero3d" aria-label="3-D view of the first three principal components"></canvas></div><div class="pcap"><b>PCA, 3-D</b><span>drag to rotate</span></div></div>`
    +panel('heroA','AnchorMap',true,'heroACap')+panel('heroU','UMAP',false,'heroUCap');
  const c3=$('#hero3d');
  c3.style.touchAction='none'; c3.style.cursor='grab';
  c3.addEventListener('pointerdown',e=>{rot.drag=true; rot.lx=e.clientX; rot.ly=e.clientY; c3.setPointerCapture(e.pointerId);});
  c3.addEventListener('pointermove',e=>{if(!rot.drag) return; rot.ay+=(e.clientX-rot.lx)*0.01; rot.ax+=(e.clientY-rot.ly)*0.01; rot.lx=e.clientX; rot.ly=e.clientY; draw3d(c3,D);});
  const end=()=>{rot.drag=false; rot.auto=false; clearTimeout(rot.rt); if(!RM) rot.rt=setTimeout(()=>{rot.auto=true;},3000);}; c3.addEventListener('pointerup',end); c3.addEventListener('pointercancel',end);
  // demo
  $('#demoGrid').innerHTML=M.map(m=>panel('dm_'+m,m,m==='AnchorMap','dmc_'+m,true)).join('');
  M.forEach(m=>{const cv=$('#dm_'+m); cv.addEventListener('click',e=>pick(cv,e)); cv.addEventListener('pointermove',e=>hover(cv,e)); cv.addEventListener('pointerleave',()=>{$('#tip').style.display='none';});});
  $('#demoGroups').innerHTML=D.groups.map((g,i)=>`<button type="button" class="chip" data-g="${i}"><i style="display:inline-block;width:9px;height:9px;border-radius:50%;background:${D.colors[i]};margin-right:6px"></i>${g}</button>`).join('');
  $('#demoGroups').querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{const g=+b.dataset.g; const ids=[]; for(let i=0;i<D.n;i++) if(D.labels[i]===g) ids.push(i); select(ids[Math.floor(ids.length/2)]);}));
  // groups
  if(state.grpStart[cur]==null) state.grpStart[cur]=0;
  $('#grpStart').innerHTML=D.groups.map((g,i)=>`<button type="button" data-g="${i}" aria-pressed="${i===state.grpStart[cur]}">${g}</button>`).join('');
  $('#grpStart').querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{ anim.gpulse=0; runAnim('lines',700);state.grpStart[cur]=+b.dataset.g; $('#grpStart').querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x===b)); renderGroups();}));
  const oth=$('#grpOther'); oth.innerHTML=M.filter(m=>m!=='AnchorMap').map(m=>`<option${m===state.grpOther?' selected':''}>${m}</option>`).join(''); oth.onchange=()=>{state.grpOther=oth.value; renderGroups(); runAnim('lines',700);};
  $('#grpGrid').innerHTML=panel('gp_pca','PCA (reference: PC1 and PC2)',false,'gpc_pca')+panel('gp_a','AnchorMap',true,'gpc_a')+`<div class="pnl" id="gpOtherPnl"></div>`;
  // shepard + genes
  $('#shepGrid').innerHTML=M.map(m=>panel('sh_'+m,m,m==='AnchorMap','shc_'+m)).join('');
  if(!state.gene[cur]||!D.exprArr[state.gene[cur]]) state.gene[cur]=D.genes[0].name;
  $('#geneChips').innerHTML=D.genes.map(g=>`<button type="button" data-gene="${g.name}" aria-pressed="${g.name===state.gene[cur]}">${g.name}</button>`).join('');
  $('#geneChips').querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{state.gene[cur]=b.dataset.gene; $('#geneChips').querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x===b)); renderGenes();}));
  $('#geneGrid').innerHTML=M.map(m=>panel('gn_'+m,m,m==='AnchorMap','gnc_'+m)).join('');
}

// ---------- hero ----------
function renderHero(){
  draw3d($('#hero3d'),D);
  for(const [id,m,cap] of [['heroA','AnchorMap','heroACap'],['heroU','UMAP','heroUCap']]){
    drawMap($('#'+id),D,m,state.heroCol==='type'?'type':'pos');
    const s=D.metrics[m]; $('#'+cap).innerHTML=`<b>${m}</b><span>centroid order ${fmt(s.cco)}</span><span class="sc">10-NN recall ${fmt(s.nn10,3)}, distance rho ${fmt(s.rho)}</span>`;
  }
  $('#heroLegend').innerHTML=state.heroCol==='type'?D.groups.map((g,i)=>`<span><i style="background:${D.colors[i]}"></i>${g}</span>`).join(''):'<span class="ramp"><span>position in PC1, PC2, PC3 mapped to red, green, blue</span></span>';
  const a=D.metrics.AnchorMap,u=D.metrics.UMAP,t=D.metrics['t-SNE'];
  const hs=$('#hstats');
  hs.innerHTML=`<div><b data-count="${a.cco}">${fmt(a.cco)}</b><span>AnchorMap centroid-order correlation, ${DS[cur].name} (UMAP ${fmt(u.cco)}, t-SNE ${fmt(t.cco)})</span></div><div><b data-count="${a.rho}">${fmt(a.rho)}</b><span>AnchorMap distance correlation rho (UMAP ${fmt(u.rho)})</span></div><div><b data-count="${a.nn10}" data-k="3">${fmt(a.nn10,3)}</b><span>AnchorMap 10-NN recall (t-SNE ${fmt(t.nn10,3)}, UMAP ${fmt(u.nn10,3)})</span></div>`;
  countUp(hs);
  $('#heroCap').textContent=DS[cur].long+'.';
}

// ---------- why scatter ----------
function renderWhy(){
  const svg=$('#scatter'); const W=640,H=440,L=64,Rm=26,T=22,B=58;
  const xs=M.map(m=>D.metrics[m].nn10), ys=M.map(m=>D.metrics[m].cco);
  const x0=0, x1=Math.ceil(Math.max(...xs)*10+0.5)/10, y0=0, y1=1;
  const X=v=>L+(v-x0)/(x1-x0)*(W-L-Rm), Y=v=>H-B-(v-y0)/(y1-y0)*(H-T-B);
  let s='';
  for(let t=0;t<=x1+1e-9;t+=0.05){s+=`<line x1="${X(t)}" x2="${X(t)}" y1="${T}" y2="${H-B}" stroke="#e3e8e5"/><text x="${X(t)}" y="${H-B+20}" text-anchor="middle" font-size="13" fill="#4d5f68">${t.toFixed(2)}</text>`;}
  for(let t=0;t<=1.001;t+=0.2){s+=`<line y1="${Y(t)}" y2="${Y(t)}" x1="${L}" x2="${W-Rm}" stroke="#e3e8e5"/><text x="${L-10}" y="${Y(t)+4}" text-anchor="end" font-size="13" fill="#4d5f68">${t.toFixed(1)}</text>`;}
  s+=`<text x="${(L+W-Rm)/2}" y="${H-14}" text-anchor="middle" font-size="14" fill="#0f2230">Local: 10-nearest-neighbour recall</text><text transform="translate(18 ${(T+H-B)/2}) rotate(-90)" text-anchor="middle" font-size="14" fill="#0f2230">Global: cell-type centroid order</text>`;
  const placed=[];
  M.forEach(m=>{const x=X(D.metrics[m].nn10), y=Y(D.metrics[m].cco); const me=m==='AnchorMap';
    s+=`<circle cx="${x}" cy="${y}" r="${me?9:6.5}" fill="${me?'#c2417a':'#3e8f97'}" stroke="#fff" stroke-width="1.5"/>`;
    let lx=x+12, anchor='start'; if(x>W-Rm-90){lx=x-12; anchor='end';}
    let ly=y+5; placed.push([lx,ly]);
    s+=`<text x="${lx}" y="${ly}" text-anchor="${anchor}" font-size="${me?16:14}" font-weight="${me?700:500}" fill="${me?'#c2417a':'#0f2230'}">${m}</text>`;});
  svg.innerHTML=s;
  const a=D.metrics.AnchorMap;
  const bestLocal=M.slice().sort((p,q)=>D.metrics[q].nn10-D.metrics[p].nn10)[0];
  const bestGlob=M.slice().sort((p,q)=>D.metrics[q].cco-D.metrics[p].cco)[0];
  $('#whyAns').innerHTML=`<div><b>${bestLocal}</b><span>highest 10-NN recall on ${DS[cur].name} (${fmt(D.metrics[bestLocal].nn10,3)})</span></div><div><b>${bestGlob}</b><span>highest cell-type centroid order (${fmt(D.metrics[bestGlob].cco)})</span></div><div><b>${fmt(a.cco)} vs ${fmt(D.metrics.UMAP.cco)}</b><span>centroid order, AnchorMap vs UMAP</span></div>`;
  $('#whyCap').innerHTML=`<b class="t">Figure 3.</b> Each point is one embedding of ${DS[cur].long}. Across: the share of each cell's 10 nearest neighbours in the 50-component PCA space that remain among its 10 nearest on the map. Up: Spearman correlation between distances among cell-type centroids in PCA space and on the map, which measures whether the arrangement of cell types follows the data. Takeaway: <b>${bestLocal} leads on neighbours and ${bestGlob} leads on cell-type layout here; the upper right is where both hold.</b>`;
}

// ---------- demo ----------
function bands(dist,sel){const n=dist.length; const idx=[]; for(let i=0;i<n;i++) if(i!==sel) idx.push(i); idx.sort((a,b)=>dist[a]-dist[b]); const b=new Uint8Array(n); idx.forEach((i,r)=>{b[i]=Math.min(5,Math.floor(r/idx.length*6));}); b[sel]=0; return b;}
let selDist=null, selBand=null;
function select(i){state.sel=i; if(i>=0){selDist=distFrom(D,i); selBand=bands(selDist,i);} renderDemo(); if(i>=0){anim.pulse=0; runAnim('demo',650);} else {anim.demo=1;}}
function nearest(cv,e){const v=views[cv.id]; if(!v) return -1; const r=cv.getBoundingClientRect(); const x=e.clientX-r.left, y=e.clientY-r.top; let best=-1,bd=1e9; v.xy.forEach((p,i)=>{const d=(p[0]-x)**2+(p[1]-y)**2; if(d<bd){bd=d; best=i;}}); return bd<900?best:-1;}
function pick(cv,e){const i=nearest(cv,e); if(i>=0) select(i);}
function hover(cv,e){const i=nearest(cv,e); const tip=$('#tip'); if(i<0){tip.style.display='none'; return;} let t=D.groups[D.labels[i]]; if(state.sel>=0&&i!==state.sel){const dd=selDist; const rank=Array.from(dd).filter(v=>v<dd[i]).length; t+=`: distance rank ${rank} of ${D.n-1}`;} tip.textContent=t; tip.style.display='block'; tip.style.left=(e.clientX+12)+'px'; tip.style.top=(e.clientY+12)+'px';}
function ringScore(d,m,sel,dist){
  // share of the 50 nearest cells in PCA space (excluding itself) that are among the 50 nearest on the map
  const n=d.n, k=15; const ids=[]; for(let i=0;i<n;i++) if(i!==sel) ids.push(i);
  const a=ids.slice().sort((x,y)=>dist[x]-dist[y]).slice(0,k);
  const Y=d.maps[m], p=Y[sel]; const dm=i=>(Y[i][0]-p[0])**2+(Y[i][1]-p[1])**2;
  const b=new Set(ids.slice().sort((x,y)=>dm(x)-dm(y)).slice(0,k));
  return a.filter(i=>b.has(i)).length/k;
}
function renderDemo(){
  const sel=state.sel;
  M.forEach(m=>{
    drawMap($('#dm_'+m),D,m,sel>=0?'dist':'type',{sel,dist:selDist,band:selBand});
    const s=D.metrics[m];
    let extra=`<span class="sc">local: 10-NN recall ${fmt(s.nn10,3)}. global: distance rho ${fmt(s.rho)}, centroid order ${fmt(s.cco)}</span>`;
        $('#dmc_'+m).innerHTML=`<b>${m}</b>`+extra;
  });
  if(sel>=0){$('#demoInfo').textContent=`Picked cell ${sel+1}, ${D.groups[D.labels[sel]]}. Colours show true distance from it in PCA space.`;}
  else {$('#demoInfo').textContent='No cell picked. Colours show cell type.';}
  $('#demoCap').innerHTML=`<b class="t">Figure 4.</b> Six embeddings of ${DS[cur].long}, all drawn from the same 50 principal components. Click a cell, or pick a cell type to start from its middle cell. The picked cell is circled, and every other cell takes the colour of its distance band: six bands of equal cell count, magenta nearest, blue farthest, measured in PCA space. The score lines under each panel give the map-wide scores. Takeaway: <b>rings of one colour around the picked cell mean local distances survived; bands that stay ordered from magenta to blue across the whole panel mean the layout did too.</b>`;
}

const anim={lines:1, demo:1, pulse:null, gpulse:null};
// ---------- groups ----------
function insetP(P,d,w,h){ if(d.groups.length<=10) return P; const ml=Math.min(62,w*0.17), mr=Math.min(58,w*0.16), mt=40, mb=20;
  const sx=(w-ml-mr)/w, sy=(h-mt-mb)/h; return {tx:(p)=>{const q=P.tx(p); return [ml+q[0]*sx, mt+q[1]*sy];}}; }

function drawLines(ctx,d,m,P,xy,g,w){
  const G=d.groups.length; const C=m==='PCA'?null:d.cen[m];
  const cp=(k)=> m==='PCA'? P.tx([pca2(d,k)[0],pca2(d,k)[1]]) : P.tx(C[k]);
  let dmax=0; for(let b=0;b<G;b++) dmax=Math.max(dmax,d.DX[g][b]);
  const oth=[]; for(let b=0;b<G;b++) if(b!==g) oth.push(b);
  oth.sort((a,b)=>d.DX[g][b]-d.DX[g][a]);
  const a0=cp(g);
  const fs=Math.max(10,Math.min(13,w/34));
        const topY=30+fs*0.6; // keep labels clear of the panel title
  const lp=anim.lines; for(const b of oth){const p=cp(b); ctx.strokeStyle=rampCol(DIST,d.DX[g][b]/dmax); ctx.lineWidth=2.2; ctx.globalAlpha=.95; ctx.beginPath(); ctx.moveTo(a0[0],a0[1]); ctx.lineTo(a0[0]+(p[0]-a0[0])*lp,a0[1]+(p[1]-a0[1])*lp); ctx.stroke(); ctx.globalAlpha=1;}
  for(let k=0;k<G;k++){const p=cp(k); dot(ctx,p[0],p[1],k===g?7:4.5,k===g?'#0b1f2a':d.colors[k],1); ctx.lineWidth=1.5; ctx.strokeStyle='#fff'; ctx.beginPath(); ctx.arc(p[0],p[1],k===g?7:4.5,0,Math.PI*2); ctx.stroke();}
  ctx.font=`600 ${fs}px Inter, sans-serif`; ctx.textBaseline='middle';
  const H=ctx.canvas.height/(window.devicePixelRatio||1);
  const cxs=[]; for(let k=0;k<G;k++) cxs.push(cp(k));

  const L=[];
  for(let k=0;k<G;k++){const p=cxs[k], t=d.groups[k], tw=ctx.measureText(t).width;
    // start just above-right of the point
    L.push({k,t,tw,hh:fs+3,x:p[0]+tw/2+7,y:p[1]-fs*0.9});}
  // Label placement: search candidate positions around each centroid, then relax.
  {
    const pad=3, gapX=4, gapY=2;
    const TT=[0,52,w,30];
    const cand=[];
    for(let k=0;k<G;k++){const p=cxs[k], l=L[k], cs=[];
      for(const r of [fs*0.9+7, fs*0.9+16, fs*0.9+28, fs*0.9+44, fs*0.9+64]){
        for(let a=0;a<16;a++){const th=-Math.PI/2+a*Math.PI/8; const ux=Math.cos(th), uy=Math.sin(th);
          const ex=l.tw/2*Math.abs(ux)+l.hh/2*Math.abs(uy);
          cs.push([p[0]+ux*(r+ex), p[1]+uy*(r+ex*0.6)]);}
      }
      cs.push([p[0],p[1]-fs-6],[p[0],p[1]+fs+6]);
      cand.push(cs);}
    const clamp=(l)=>{l.x=Math.max(l.tw/2+pad,Math.min(w-l.tw/2-pad,l.x)); l.y=Math.max(Math.max(topY,l.hh/2+pad),Math.min(H-l.hh/2-pad,l.y));};
    const ov=(A,B)=>{const ox=(A.tw+B.tw)/2+gapX-Math.abs(A.x-B.x), oy=(A.hh+B.hh)/2+gapY-Math.abs(A.y-B.y); return (ox>0&&oy>0)?ox*oy:0;};
    const cost=(k,x,y,placed)=>{const l=L[k]; const t={x,y,tw:l.tw,hh:l.hh}; let c=0;
      for(const j of placed) c+=ov(t,L[j])*6;
      const bx=[x-l.tw/2-3,y-l.hh/2-3,x+l.tw/2+3,y+l.hh/2+3];
      for(let j=0;j<G;j++){const q=cxs[j]; if(q[0]>bx[0]&&q[0]<bx[2]&&q[1]>bx[1]&&q[1]<bx[3]) c+= j===k?120:260;}
      if(bx[0]<TT[2]&&bx[2]>TT[0]&&bx[1]<TT[3]&&bx[3]>TT[1]) c+=400;
      if(x-l.tw/2<1||x+l.tw/2>w-1||y-l.hh/2<topY-4||y+l.hh/2>H-1) c+=300;
      const p=cxs[k]; c+=Math.hypot(x-p[0],y-p[1])*0.9;
      return c;};
    if(G>10){
      // dense maps: labels in columns at the left and right margins, ordered by centroid height, with leader lines
      let cx=0; cxs.forEach(q=>{cx+=q[0];}); cx/=G;
      const idx=[...Array(G).keys()];
      let left=idx.filter(k=>cxs[k][0]<cx), right=idx.filter(k=>cxs[k][0]>=cx);
      // balance columns if very uneven
      const byX=idx.slice().sort((i,j)=>cxs[i][0]-cxs[j][0]);
      if(left.length<G*0.3||right.length<G*0.3){ left=byX.slice(0,Math.ceil(G/2)); right=byX.slice(Math.ceil(G/2)); }
      const yTop=topY+2, yBot=H-6;
      for(const [col,side] of [[left,'L'],[right,'R']]){
        col.sort((i,j)=>cxs[i][1]-cxs[j][1]);
        const n=col.length; if(!n) continue;
        const step=Math.min(fs+5,(yBot-yTop)/Math.max(1,n));
        const ys=col.map(k=>cxs[k][1]);
        // enforce spacing, keep close to centroid heights
        for(let it=0;it<300;it++){
          for(let i=0;i<n-1;i++){const d=ys[i+1]-ys[i]; if(d<step){const s=(step-d)/2; ys[i]-=s; ys[i+1]+=s;}}
          if(ys[0]<yTop+step/2) ys[0]=yTop+step/2;
          for(let i=0;i<n-1;i++){if(ys[i+1]-ys[i]<step) ys[i+1]=ys[i]+step;}
          if(ys[n-1]>yBot-step/2){ys[n-1]=yBot-step/2; for(let i=n-2;i>=0;i--){if(ys[i+1]-ys[i]<step) ys[i]=ys[i+1]-step;}}
        }
        col.forEach((k,i)=>{const l=L[k]; l.y=ys[i]; l.x= side==='L'? l.tw/2+4 : w-l.tw/2-4; l.side=side;});
      }
    } else {

    const order=[...Array(G).keys()];
    // place most crowded centroids first
    order.sort((i,j)=>{const cr=k=>{let s=0; for(let q=0;q<G;q++) s+=1/(1+Math.hypot(cxs[k][0]-cxs[q][0],cxs[k][1]-cxs[q][1])/30); return s;}; return cr(j)-cr(i);});
    const placed=[];
    for(const k of order){let best=null,bc=1e18;
      for(const [x0,y0] of cand[k]){const l=L[k]; const sv=[l.x,l.y]; l.x=x0; l.y=y0; clamp(l); const c=cost(k,l.x,l.y,placed); l.x=sv[0]; l.y=sv[1];
        if(c<bc){bc=c; best=[x0,y0];}}
      L[k].x=best[0]; L[k].y=best[1]; clamp(L[k]); placed.push(k);}
    // local improvement passes
    for(let pass=0;pass<3;pass++) for(const k of order){const others=placed.filter(j=>j!==k); let best=[L[k].x,L[k].y], bc=cost(k,L[k].x,L[k].y,others);
      for(const [x0,y0] of cand[k]){const l=L[k]; const sv=[l.x,l.y]; l.x=x0; l.y=y0; clamp(l); const c=cost(k,l.x,l.y,others); const xy=[l.x,l.y]; l.x=sv[0]; l.y=sv[1];
        if(c<bc-1e-6){bc=c; best=xy;}}
      L[k].x=best[0]; L[k].y=best[1];}
    // final overlap resolution
    for(let it=0;it<200;it++){let moved=false;
      for(let i=0;i<G;i++) for(let j=i+1;j<G;j++){const A=L[i],B=L[j];
        const ox=(A.tw+B.tw)/2+gapX-Math.abs(A.x-B.x), oy=(A.hh+B.hh)/2+gapY-Math.abs(A.y-B.y);
        if(ox>0&&oy>0){moved=true; if(oy<ox){const s=(A.y<=B.y?-1:1)*oy/2; A.y+=s; B.y-=s;} else {const s=(A.x<=B.x?-1:1)*ox/2; A.x+=s; B.x-=s;}}}
      for(const l of L){const bx=[l.x-l.tw/2-2,l.y-l.hh/2-2,l.x+l.tw/2+2,l.y+l.hh/2+2];
        if(bx[0]<TT[2]&&bx[2]>TT[0]&&bx[1]<TT[3]){l.y=TT[3]+l.hh/2+2; moved=true;}
        for(let j=0;j<G;j++){const q=cxs[j]; if(q[0]>bx[0]-4&&q[0]<bx[2]+4&&q[1]>bx[1]-4&&q[1]<bx[3]+4){const dy=l.y-q[1]; l.y+=(dy>=0?1:-1)*1.2; moved=true;}}
        clamp(l);}
      if(!moved) break;}
  }
  }
  for(const l of L){const p=cxs[l.k]; const lx=Math.max(l.x-l.tw/2,Math.min(p[0],l.x+l.tw/2)), ly=Math.max(l.y-l.hh/2,Math.min(p[1],l.y+l.hh/2));
    if(Math.hypot(lx-p[0],ly-p[1])>fs*0.9){ctx.save(); ctx.strokeStyle='rgba(60,80,90,.5)'; ctx.lineWidth=1; ctx.beginPath(); ctx.moveTo(p[0],p[1]); ctx.lineTo(lx,ly); ctx.stroke(); ctx.restore();}}
  ctx.textAlign='center';
  for(const l of L){ctx.lineWidth=3; ctx.strokeStyle='rgba(255,255,255,.92)'; ctx.strokeText(l.t,l.x,l.y); ctx.fillStyle=l.k===g?'#0b1f2a':'#243842'; ctx.fillText(l.t,l.x,l.y);}
  if(anim.gpulse!=null&&anim.gpulse<1){const t=anim.gpulse; ctx.save(); ctx.strokeStyle='#0b1f2a'; ctx.lineWidth=2; ctx.globalAlpha=1-t; ctx.beginPath(); ctx.arc(a0[0],a0[1],8+34*t,0,Math.PI*2); ctx.stroke(); ctx.restore();}
  ctx.textAlign='start';
}
let pca2cache={};
function pca2(d,g){ if(!pca2cache[cur]){const G=d.groups.length, C=[]; for(let k=0;k<G;k++){let x=0,y=0,n=0; for(let i=0;i<d.n;i++) if(d.labels[i]===k){x+=d.pca3[i][0]; y+=d.pca3[i][1]; n++;} C.push([x/n,y/n]);} pca2cache[cur]={C, pts:d.pca3.map(p=>[p[0],p[1]])};} return pca2cache[cur].C[g];}
function orderAgree(d,m,g){const G=d.groups.length; const oth=[]; for(let b=0;b<G;b++) if(b!==g) oth.push(b);
  const C=d.cen[m]; const dm=b=>Math.hypot(C[g][0]-C[b][0],C[g][1]-C[b][1]);
  const t=oth.slice().sort((a,b)=>d.DX[g][a]-d.DX[g][b]), p=oth.slice().sort((a,b)=>dm(a)-dm(b));
  let k=0; for(let i=0;i<t.length;i++) if(t[i]===p[i]) k++; return [k,oth.length];}
function renderGroups(){
  const g=state.grpStart[cur]; const o=state.grpOther;
  $('#gpOtherPnl').outerHTML=panel('gp_o',o,false,'gpc_o').replace('class="pnl"','class="pnl" id="gpOtherPnl"');
  // PCA panel uses pca3 first two coords
  {const cv=$('#gp_pca'); const {ctx,w,h}=setup(cv); ctx.clearRect(0,0,w,h); const pts=pca2cache[cur]?pca2cache[cur].pts:(pca2(D,0),pca2cache[cur].pts); let P=proj(pts,w,h,18); P=insetP(P,D,w,h); const r=radius(D.n,w);
    for(let i=0;i<D.n;i++){const q=P.tx(pts[i]); dot(ctx,q[0],q[1],r,D.colors[D.labels[i]],0.55);} drawLines(ctx,D,'PCA',P,null,g,w);}
  drawMap($('#gp_a'),D,'AnchorMap','type',{lines:g,rs:.9});
  drawMap($('#gp_o'),D,o,'type',{lines:g,rs:.9});
  const G=D.groups.length;
  const rows=[['PCA (PC1, PC2)',null],['AnchorMap','AnchorMap'],[o,o]];
  const ids=['gpc_pca','gpc_a','gpc_o'];
  rows.forEach(([nm,m],j)=>{let k,t; if(m===null){ // PCA reference agreement
      const C=pca2cache[cur].C; const oth=[]; for(let b=0;b<G;b++) if(b!==g) oth.push(b); const dm=b=>Math.hypot(C[g][0]-C[b][0],C[g][1]-C[b][1]);
      const a=oth.slice().sort((x,y)=>D.DX[g][x]-D.DX[g][y]), p=oth.slice().sort((x,y)=>dm(x)-dm(y)); k=0; for(let i=0;i<a.length;i++) if(a[i]===p[i]) k++; t=oth.length;}
    else {[k,t]=orderAgree(D,m,g);}
    $('#'+ids[j]).innerHTML=`<b>${nm}</b><span>${k} of ${t} other types in the right distance rank</span>`;});
  // table
  let h=`<thead><tr><th>Method</th><th>Other types placed at the right distance rank, all starting types</th><th>Nearest other type correct</th><th>Centroid order correlation</th></tr></thead><tbody>`;
  M.forEach(m=>{const r=D.group_order[m]; h+=`<tr class="${m==='AnchorMap'?'hl':''}"><td>${m}</td><td>${r.agree} of ${r.tot}</td><td>${r.nn_ok} of ${G}</td><td>${fmt(r.cco)}</td></tr>`;});
  $('#grpTable').innerHTML=h+'</tbody>';
  const ra=D.group_order.AnchorMap, ro=D.group_order[o];
  $('#grpCap').innerHTML=`<b class="t">Figure 5.</b> ${DS[cur].long}. Lines start at the centroid of ${D.groups[g]} and end at the centroid of every other cell type. Line colour encodes the distance between those centroids in the 50-component PCA space, from magenta (nearest) to blue (farthest), scaled to the farthest type from ${D.groups[g]}. The left panel is the reference view, PC1 against PC2. The number under each panel counts, for this starting type, how many of the other types fall at the same position in the distance ranking on the map as in PCA space. The table repeats the count over every starting type. Takeaway: <b>AnchorMap places ${ra.agree} of ${ra.tot} type pairs at the right distance rank, against ${ro.agree} of ${ro.tot} for ${o}.</b>`;
}

// ---------- shepard ----------
function renderShepard(){
  const n=D.n, NP=60000; let seed=7; const rnd=()=>{seed=(seed*1664525+1013904223)>>>0; return seed/4294967296;};
  const ii=new Int32Array(NP), jj=new Int32Array(NP); let c=0; while(c<NP){const a=Math.floor(rnd()*n), b=Math.floor(rnd()*n); if(a!==b){ii[c]=a; jj[c]=b; c++;}}
  const np=D.npc, X=D.X; const dx=new Float64Array(NP);
  for(let p=0;p<NP;p++){let s=0; for(let k=0;k<np;k++){const t=X[ii[p]*np+k]-X[jj[p]*np+k]; s+=t*t;} dx[p]=s;}
  const rank=(arr)=>{const idx=Array.from(arr.keys()).sort((a,b)=>arr[a]-arr[b]); const r=new Float64Array(arr.length); idx.forEach((v,i)=>r[v]=i/(arr.length-1)); return r;};
  const rx=rank(dx); const B=40;
  M.forEach(m=>{
    const Y=D.maps[m]; const dy=new Float64Array(NP); for(let p=0;p<NP;p++){const a=ii[p],b=jj[p]; dy[p]=(Y[a][0]-Y[b][0])**2+(Y[a][1]-Y[b][1])**2;}
    const ry=rank(dy); const H=new Float64Array(B*B);
    for(let p=0;p<NP;p++){const x=Math.min(B-1,Math.floor(rx[p]*B)), y=Math.min(B-1,Math.floor(ry[p]*B)); H[x*B+y]++;}
    const cv=$('#sh_'+m); const {ctx,w,h}=setup(cv); ctx.fillStyle='#fff'; ctx.fillRect(0,0,w,h);
    const pad=10, top=26; const S=Math.min(w-2*pad,h-top-pad); const ox=(w-S)/2, oy=top+(h-top-pad-S)/2;
    let mx=0; for(const v of H) mx=Math.max(mx,v); mx=Math.sqrt(mx);
    for(let x=0;x<B;x++) for(let y=0;y<B;y++){const v=Math.sqrt(H[x*B+y])/mx; if(v<=0) continue; ctx.fillStyle=rampCol([[255,255,255],[244,200,219],[214,92,150],[150,30,95],[70,10,50]],v); ctx.fillRect(ox+x*S/B, oy+(B-1-y)*S/B, S/B+0.5, S/B+0.5);}
    ctx.strokeStyle='#d5dcd8'; ctx.strokeRect(ox,oy,S,S);
    $('#shc_'+m).innerHTML=`<b>${m}</b><span>rho ${fmt(D.metrics[m].rho)}</span>`;
  });
  const best=M.slice().sort((a,b)=>D.metrics[b].rho-D.metrics[a].rho)[0];
  $('#shepCap').innerHTML=`<b class="t">Figure 6.</b> Rank histograms for ${DS[cur].long}. For 60,000 random pairs of cells, the horizontal axis is the rank of the pair's distance in the 50-component PCA space and the vertical axis is the rank of its distance on the map. Darker bins hold more pairs, on a square-root scale. A map that keeps all distances puts the pairs on the diagonal; horizontal spread means pairs that are far apart in the data land at many different distances on the map. Rho under each panel is the Spearman correlation over 200,000 random pairs, computed in Python and saved with the scores. Takeaway: <b>${best} has the highest distance correlation on this dataset (rho ${fmt(D.metrics[best].rho)}).</b>`;
}

// ---------- genes ----------
function renderGenes(){
  const g=state.gene[cur]; const info=D.genes.find(x=>x.name===g);
  M.forEach(m=>{drawMap($('#gn_'+m),D,m,'gene',{gene:g}); $('#gnc_'+m).innerHTML=`<b>${m}</b>`;});
  $('#geneDesc').textContent=`${g}: ${info.desc}. Detected in ${Math.round(info.pct*100)}% of cells.`;
  $('#geneCap').innerHTML=`<b class="t">Figure 7.</b> Log-normalised expression of ${g} (${info.desc}) in ${DS[cur].long}, shown on the six embeddings. Grey marks no detected expression; pink to dark magenta marks increasing expression, scaled to the 99th percentile of expressing cells and clipped to 255 levels for display. Expressing cells are drawn on top. Takeaway: <b>a marker that belongs to one lineage should form one region; compare where it lands on each map with the cell-type colours in Figure 1.</b>`;
}

// ---------- scores ----------
function renderScores(){
  const cols=[['nn10','10-NN recall',3],['trust','Trustworthiness',3],['cont','Continuity',3],['rho','Distance rho',3],['demap','DEMaP',3],['cco','Centroid order',3]];
  let h='<thead><tr><th>Method</th>'+cols.map(c=>`<th>${c[1]}</th>`).join('')+'</tr></thead><tbody>';
  const best={}; cols.forEach(c=>{best[c[0]]=Math.max(...M.map(m=>D.metrics[m][c[0]]));});
  M.forEach(m=>{h+=`<tr class="${m==='AnchorMap'?'hl':''}"><td>${m}</td>`+cols.map(c=>{const v=D.metrics[m][c[0]]; return `<td class="${Math.abs(v-best[c[0]])<1e-9?'best':''}">${fmt(v,c[2])}</td>`;}).join('')+'</tr>';});
  $('#scoreTable').innerHTML=h+'</tbody>';
  const wins=cols.map(c=>{const b=M.filter(m=>Math.abs(D.metrics[m][c[0]]-best[c[0]])<1e-9)[0]; return `${c[1]}: ${b}`;});
  $('#scoreCap').innerHTML=`<b class="t">Table 2.</b> Scores for ${DS[cur].long}. Inputs are the 50 principal components; every method ran at its library defaults with seed 0. Trustworthiness and continuity use scikit-learn's trustworthiness with k = 10, continuity by swapping the two spaces. Best value per column in magenta. Column leaders: ${wins.join('; ')}. Takeaway: <b>read local and global columns separately; the right map depends on whether the figure is used to name clusters or to compare cell types.</b>`;
}

// ---------- code replay ----------
const CODE={
'prep.py':`<span class="c"># Normalise, log1p, 2,000 highly variable genes, scale, 50 PCs</span>
raw = ad.AnnData(X=p.raw.X.copy(), obs=p.obs.copy(), ...)
sc.pp.normalize_total(raw, target_sum=1e4); sc.pp.log1p(raw)
sc.pp.highly_variable_genes(raw, n_top_genes=2000)
h = raw[:, raw.var.highly_variable].copy(); sc.pp.scale(h, max_value=10)
sc.tl.pca(h, n_comps=50, random_state=0)`,
'embed.py':`<span class="c"># Six embeddings, defaults, seed 0, same 50-PC input</span>
X = np.load(f'data/{ds}_pca.npy').astype(np.float64)
run('PCA',       lambda: PCA(n_components=2, random_state=0).fit_transform(X))
run('UMAP',      lambda: umap.UMAP(random_state=0).fit_transform(X))
run('t-SNE',     lambda: openTSNE.TSNE(random_state=0, n_jobs=6).fit(X))
run('PaCMAP',    lambda: pacmap.PaCMAP(random_state=0).fit_transform(X, init='pca'))
run('PHATE',     lambda: phate.PHATE(random_state=0, verbose=False, n_jobs=6).fit_transform(X))
run('AnchorMap', lambda: AnchorMap(random_state=0).fit_transform(X))`,
'metrics.py':`<span class="c"># Local and global scores against the 50-PC reference</span>
rec  = np.mean([len(set(a)&set(b))/10 for a,b in zip(NX[10],NY[10])])
tw   = trustworthiness(X, Y, n_neighbors=10)
cont = trustworthiness(Y, X, n_neighbors=10)
rho  = spearmanr(dX, dY).statistic
cco  = spearmanr(cdist(cX), cdist(cY)).statistic`};
function buildCode(){const t=$('#codeTabs'); t.innerHTML=Object.keys(CODE).map((k,i)=>`<button type="button" data-k="${k}" aria-pressed="${i===0}">${k}</button>`).join(''); t.querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{t.querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x===b)); $('#codeView').innerHTML=CODE[b.dataset.k];})); $('#codeView').innerHTML=CODE['prep.py'];}

// ---------- misc ----------
function countUp(root){ if(RM) return; root.querySelectorAll('[data-count]').forEach(el=>{const v=+el.dataset.count, k=+(el.dataset.k||2); const t0=performance.now(), dur=900; function f(t){const p=Math.min(1,(t-t0)/dur); el.textContent=fmt(v*(1-Math.pow(1-p,3)),k); if(p<1) requestAnimationFrame(f);} requestAnimationFrame(f);});}
function renderAll(){renderHero(); renderWhy(); renderDemo(); renderGroups(); renderShepard(); renderGenes(); renderScores();}
function reveal(){const els=$$('.reveal'); if(RM||!('IntersectionObserver' in window)){els.forEach(e=>e.classList.add('in')); return;} const io=new IntersectionObserver(es=>{es.forEach(e=>{if(e.isIntersecting){e.target.classList.add('in'); io.unobserve(e.target);}})},{threshold:.15}); els.forEach(e=>io.observe(e));}

function init(){
  if(!window.MAPCHECK){document.body.insertAdjacentHTML('afterbegin','<p class="loading">Data file missing.</p>'); return;}
  D=load(cur); setPosRange(D); dsButtons(); buildDynamic(); buildCode(); renderAll(); reveal();
  $('#demoClear').addEventListener('click',()=>select(-1));
  $('#heroCol').querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{state.heroCol=b.dataset.c; $('#heroCol').querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x===b)); renderHero();}));
  let rt; window.addEventListener('resize',()=>{clearTimeout(rt); rt=setTimeout(renderAll,150);});
  requestAnimationFrame(animate3d);
}
if(document.readyState==='loading') document.addEventListener('DOMContentLoaded',init); else init();

// ---------- animations: morph, pulses, trust bars ----------
const easeIO=t=>t<0.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2;
const animRun={};
function runAnim(kind,dur){
  if(animRun[kind]) cancelAnimationFrame(animRun[kind]);
  if(RM){anim[kind]=1; if(kind==='lines') anim.gpulse=null; if(kind==='demo') anim.pulse=null; return;}
  anim[kind]=0; const t0=performance.now();
  const step=t=>{const p=Math.min(1,(t-t0)/dur); anim[kind]=easeIO(p);
    if(kind==='lines') anim.gpulse=p; if(kind==='demo') anim.pulse=p;
    if(kind==='lines') renderGroups(); else renderDemo();
    if(p<1) animRun[kind]=requestAnimationFrame(step); else {animRun[kind]=null; if(kind==='lines'){anim.gpulse=null; renderGroups();} else {anim.pulse=null; renderDemo();}}};
  animRun[kind]=requestAnimationFrame(step);
}
const _renderDemo=renderDemo;
renderDemo=function(){_renderDemo();
  if(anim.pulse!=null&&anim.pulse<1&&state.sel>=0){const t=anim.pulse;
    M.forEach(m=>{const cv=$('#dm_'+m); if(!cv) return; const v=views[cv.id]; if(!v) return; const ctx=cv.getContext('2d'); const p=v.xy[state.sel]; const r=radius(D.n,cv.getBoundingClientRect().width);
      ctx.save(); ctx.strokeStyle='#0b1f2a'; ctx.lineWidth=2; ctx.globalAlpha=1-t; ctx.beginPath(); ctx.arc(p[0],p[1],r*3.2+38*t,0,Math.PI*2); ctx.stroke(); ctx.restore();});}
};

const morph={from:'UMAP', to:'UMAP', t:1, playing:!RM, raf:null, timer:null, userPaused:false};
const MORPH_SEQ=['UMAP','AnchorMap','t-SNE','AnchorMap','PaCMAP','AnchorMap','PHATE','AnchorMap','PCA','AnchorMap'];
let morphIdx=0;
function trustParts(m){const s=D.metrics[m]; const loc=(s.trust+s.cont)/2, glo=(s.rho+s.demap+s.cco)/3; return {loc,glo,score:100*(loc+glo)/2};}
function buildMorph(){
  const seg=$('#morphSeg'); if(!seg) return;
  seg.innerHTML=M.map(m=>'<button type="button" data-m="'+m+'" aria-pressed="'+(m===morph.to)+'">'+m+'</button>').join('');
  seg.querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{stopAuto(true); morphTo(b.dataset.m);}));
  const pb=$('#morphPlay'); pb.onclick=()=>{ if(morph.playing){stopAuto(true);} else {morph.userPaused=false; morph.playing=true; setPlayLabel(); scheduleAuto(300);} };
  setPlayLabel();
}
function setPlayLabel(){const pb=$('#morphPlay'); if(!pb) return; pb.textContent=morph.playing?'Pause auto-morph':'Play auto-morph'; pb.setAttribute('aria-pressed',morph.playing);}
function stopAuto(user){morph.playing=false; clearTimeout(morph.timer); if(user) morph.userPaused=true; setPlayLabel();}
function scheduleAuto(ms){clearTimeout(morph.timer); if(!morph.playing||RM) return; morph.timer=setTimeout(()=>{morphIdx=(morphIdx+1)%MORPH_SEQ.length; let nx=MORPH_SEQ[morphIdx]; if(nx===morph.to){morphIdx=(morphIdx+1)%MORPH_SEQ.length; nx=MORPH_SEQ[morphIdx];} morphTo(nx,true);},ms);}
function morphSync(){ const sg=$('#morphSeg'); if(sg) sg.querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',x.dataset.m===morph.to)); }
let morphScreen={wh:[0,0]};
function morphCoords(){
  const cv=$('#morphCv'); if(!cv) return; const {w,h}=setup(cv); morphScreen={wh:[w,h]};
  for(const m of M){const pts=D.maps[m]; const P=proj(pts,w,h,26); morphScreen[m]=pts.map(P.tx);}
}
function drawMorph(){
  const cv=$('#morphCv'); if(!cv) return; const {ctx,w,h}=setup(cv); ctx.clearRect(0,0,w,h);
  if(!morphScreen[morph.from]||morphScreen.wh[0]!==w||morphScreen.wh[1]!==h) morphCoords();
  const A=morphScreen[morph.from], B=morphScreen[morph.to], t=morph.t, r=radius(D.n,w);
  for(let i=0;i<D.n;i++){const x=A[i][0]+(B[i][0]-A[i][0])*t, y=A[i][1]+(B[i][1]-A[i][1])*t; dot(ctx,x,y,r,D.colors[D.labels[i]],0.85);}
  const label=t<1?morph.from+' to '+morph.to:morph.to;
  $('#morphTitle').textContent=label;
  const tp=trustParts(morph.to);
  $('#morphCap').innerHTML='<b>'+label+'</b><span>Map Trust Score '+fmt(tp.score,1)+'</span>';
  renderTrust(t<1?null:morph.to);
}
function morphTo(m,auto){
  if(morph.raf){cancelAnimationFrame(morph.raf); morph.raf=null;}
  const curM=morph.t<0.5?morph.from:morph.to;
  if(m===curM&&morph.t>=1){ if(auto) scheduleAuto(1800); return; }
  morph.from=curM; morph.to=m; morph.t=RM?1:0; morphSync();
  if(RM){morph.from=m; drawMorph(); if(auto) scheduleAuto(1800); return;}
  const t0=performance.now();
  const step=t=>{const p=Math.min(1,(t-t0)/700); morph.t=easeIO(p); drawMorph();
    if(p<1) morph.raf=requestAnimationFrame(step); else {morph.raf=null; morph.t=1; morph.from=m; drawMorph(); if(auto) scheduleAuto(1900);}};
  morph.raf=requestAnimationFrame(step);
}
let trustBuilt=false, trustShown=false;
function renderTrust(active){
  const box=$('#trustBox'); if(!box) return;
  if(!trustBuilt||box.dataset.ds!==cur){
    box.dataset.ds=cur;
    box.innerHTML='<p class="eyebrow">Map Trust Score, '+DS[cur].name+'</p>'+M.map(m=>{const tp=trustParts(m); return '<div class="trow'+(m==='AnchorMap'?' me':'')+'" data-m="'+m+'"><span class="tn">'+m+'</span><span class="tb"><i data-w="'+tp.score.toFixed(1)+'"></i></span><span class="tv" data-count="'+tp.score.toFixed(1)+'" data-k="1">'+fmt(tp.score,1)+'</span></div>';}).join('')+'<p class="tfoot">0 to 100. Local fidelity and global fidelity, equally weighted.</p>';
    trustBuilt=true; if(trustShown) animateTrust();
  }
  box.querySelectorAll('.trow').forEach(r=>r.classList.toggle('on',r.dataset.m===active));
}
function animateTrust(){
  const box=$('#trustBox'); if(!box) return; trustShown=true;
  box.querySelectorAll('.tb i').forEach((el,i)=>{const w=el.dataset.w+'%'; if(RM){el.style.width=w; return;} el.style.width='0%'; setTimeout(()=>{el.style.width=w;},80*i);});
  if(!RM){box.querySelectorAll('[data-count]').forEach(el=>{el.textContent=fmt(0,1);}); countUp(box);}
}
function scrollCounts(){
  const hs=$('#hstats');
  if(RM||!('IntersectionObserver' in window)){animateTrust(); return;}
  if(hs){hs.querySelectorAll('[data-count]').forEach(el=>{el.textContent=fmt(0,+(el.dataset.k||2));});
    const io=new IntersectionObserver(es=>{es.forEach(e=>{if(e.isIntersecting){countUp(hs); io.disconnect();}})},{threshold:.4}); io.observe(hs);}
  const tb=$('#trustBox'); if(tb){const io2=new IntersectionObserver(es=>{es.forEach(e=>{if(e.isIntersecting){animateTrust(); io2.disconnect();}})},{threshold:.3}); io2.observe(tb);}
}
function addScoreBars(){
  const tb=$('#scoreTable'); if(!tb) return;
  tb.querySelectorAll('tbody td').forEach(td=>{const v=parseFloat(td.textContent); if(isNaN(v)) return; const pct=Math.max(0,Math.min(1,v))*100; td.innerHTML='<span class="sv">'+td.textContent+'</span><span class="sbar"><i data-w="'+pct.toFixed(1)+'"></i></span>';});
}
const _renderScores=renderScores;
let scoresShown=false;
renderScores=function(){_renderScores(); addScoreBars(); if(scoresShown||RM) $('#scoreTable').querySelectorAll('.sbar i').forEach(el=>el.style.width=el.dataset.w+'%');};
function scoreBarsObserver(){
  const tb=$('#scoreTable'); if(!tb) return;
  if(RM||!('IntersectionObserver' in window)){scoresShown=true; tb.querySelectorAll('.sbar i').forEach(el=>el.style.width=el.dataset.w+'%'); return;}
  const io=new IntersectionObserver(es=>{es.forEach(e=>{if(e.isIntersecting){scoresShown=true; tb.querySelectorAll('.sbar i').forEach((el,i)=>{el.style.transitionDelay=(i%6)*60+'ms'; el.style.width=el.dataset.w+'%';}); io.disconnect();}})},{threshold:.25}); io.observe(tb);
}
function stagger(){
  $$('.reveal').forEach(sec=>{const p=sec.parentElement; if(!p) return; Array.from(p.children).filter(c=>c.classList&&c.classList.contains('reveal')).forEach((c,i)=>{c.style.transitionDelay=(i*110)+'ms';});});
  ['#heroTrio','#demoGrid','#grpGrid','#shepGrid','#geneGrid','.steps'].forEach(sel=>{const g=$(sel); if(!g) return; Array.from(g.children).forEach((c,i)=>{c.classList.add('stag'); c.style.transitionDelay=(i*90)+'ms';});
    if(RM||!('IntersectionObserver' in window)){Array.from(g.children).forEach(c=>c.classList.add('in')); return;}
    const io=new IntersectionObserver(es=>{es.forEach(e=>{if(e.isIntersecting){Array.from(g.children).forEach(c=>c.classList.add('in')); io.disconnect();}})},{threshold:.12}); io.observe(g);});
}
const _renderAll=renderAll;
renderAll=function(){_renderAll(); morphCoords(); if(morph.raf==null) drawMorph();};
const _setDs=setDs;
setDs=function(ds){_setDs(ds); trustBuilt=false; renderTrust(morph.to); if(trustShown) animateTrust(); if(scoresShown) $('#scoreTable').querySelectorAll('.sbar i').forEach(el=>el.style.width=el.dataset.w+'%');};
function initAnim(){
  if(!$('#morphCv')) return;
  buildMorph(); morphCoords(); drawMorph(); renderTrust('UMAP');
  stagger(); scrollCounts(); scoreBarsObserver();
  const box=$('#morphBox');
  if('IntersectionObserver' in window){const io=new IntersectionObserver(es=>{es.forEach(e=>{ if(!e.isIntersecting){clearTimeout(morph.timer);} else if(morph.playing){scheduleAuto(1200);} });},{threshold:.2}); io.observe(box);}
  if(morph.playing) scheduleAuto(2200);
  box.addEventListener('pointerdown',e=>{if(!e.target.closest('#morphPlay')&&!e.target.closest('#morphSeg')) stopAuto(true);});
}
if(document.readyState==='loading') document.addEventListener('DOMContentLoaded',initAnim); else setTimeout(initAnim,0);

})();
