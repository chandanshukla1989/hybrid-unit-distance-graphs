



"use strict";
const fs=require("node:fs");


function check(test, message = "check failed") {
  if (!test) throw Error(message);
}
const list = (n, f) => Array.from({length:n}, (_,i) => f(i));
const add = (a,b) => a.map((x,i)=>x+b[i]);
const sub = (a,b) => a.map((x,i)=>x-b[i]);
const sc = (a,k) => a.map(x=>x*k);
const uniq = P => Array.from(new Map(P.map(p=>[String(p),p])).values());
const idx = (P,x) => P.findIndex(y=>String(y)===String(x));
function edges(A) {
  return A.flatMap((N,i)=>N.filter(j=>j>i).map(j=>[i,j]));
}
function valid(A,c,k) {
  return c.length===A.length && c.every((x,i)=>Number.isInteger(x) &&
    0<=x && x<k && A[i].every(j=>x!==c[j]));
}
const Z=[0,0,0,0];
function rot([a,b,c,d]) {
  return [(a-3*c)/2,(b-d)/2,(a+c)/2,(3*b+d)/2];
}
function ring(x) {
  const p=[x];
  while(p.length<6) p.push(rot(p[p.length-1]));
  return p;
}
function norm([a,b,c,d]) {
  return [a*a+33*b*b+3*c*c+11*d*d,2*(a*b+c*d)];
}
function mgraph(P) {
  const A=P.map(()=>[]);
  for(let i=1;i<P.length;i++) for(let j=0;j<i;j++) {
    const [s,t]=norm(sub(P[i],P[j]));
    if(s===144 && t===0){A[i].push(j); A[j].push(i);}
  }
  return A;
}
// Basis z^j w^k, z=exp(2 pi i/7), w=exp(2 pi i/3), j=0..5, k=0,1.
const zero=()=>Array(12).fill(0);
function root(a,b) {
  a=(a%7+7)%7; b=(b%3+3)%3;
  return list(12,i=>(a===6?-1:+(i%6===a))*(b===2?-1:+((i>=6)==b)));
}
const one=root(0,0), w=root(0,1), w2=root(0,2);
const table=list(12,i=>list(12,j=>root(i%6+j%6,(i>=6)+(j>=6))));
function mul(a,b) {
  const c=zero();
  for(let i=0;i<12;i++) if(a[i]) for(let j=0;j<12;j++) if(b[j]) {
    const v=a[i]*b[j], r=table[i][j];
    for(let k=0;k<12;k++) c[k]+=v*r[k];
  }
  return c;
}
const conj=a=>a.map((v,i)=>sc(root(-(i%6),-(i>=6)),v)).reduce(add,zero());
function dotnorm(a) {
  const b=mul(a,conj(a));
  return b.slice(1).some(Boolean)?-1:b[0];
}
// A rational norm of D^2 must have field trace 12 D^2.

function geom21(P,D){
 const A=P.map(()=>[]),u=new Int32Array(12);let used=0;
 if(new Set(P.map(String)).size!==P.length)throw Error("duplicate");
 for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
  let xx=P[i],yy=P[j],a=0,b=0,f=0;
  for(let k=0;k<6;k++){
   let x=xx[k]-yy[k],y=xx[k+6]-yy[k+6];
   u[k]=x;u[k+6]=y;a+=x;b+=y;f+=x*x+y*y-x*y;
  }
  if(7*f-a*a-b*b+a*b!==6*D*D)continue;
  used++;
  if(dotnorm(Array.from(u))===D*D){A[i].push(j);A[j].push(i)}
 }
 return A
}

// The residue maps below are checked on all unit edges.
function paint(p,s,t) {
  let a=0,b=0;
  for(let i=0;i<12;i++){a^=(p[i]&1)&(s>>i); b^=(p[i]&1)&(t>>i);}
  return a+2*b;
}
function geometry(H,M,rotations){
const S=10n**24n,I=(k,d=1)=>[BigInt(k)*S/BigInt(d),BigInt(k)*S/BigInt(d)+(BigInt(k)*S%BigInt(d)?(k<0?0n:1n):0n)].map((v,i)=>!i&&BigInt(k)*S%BigInt(d)<0n?v-1n:v);
const sum=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]],dif=(a,b)=>sum(a,neg(b)),min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function prod(a,b){
 const p=a.flatMap(x=>b.map(y=>x*y));return [p.reduce(min)/S-1n,p.reduce(max)/S+1n]
}
function div(a,b){check(b[0]>0n);return prod(a,[S*S/b[1]-1n,S*S/b[0]+1n])}
const sq=a=>prod(a,a);
function isqrt(n){check(n>=0n);if(n==0n)return 0n;let v=n;while(true){let r=(v+n/v)/2n;if(r>=v)return v;v=r}}
const rt=a=>[isqrt(a[0]*S),isqrt(a[1]*S)+1n],o=I(1),z=I(0),h=I(1,2);
function rootIn(f,l,r){
 let a=l[0],b=r[1],sign=x=>{let d=f([x,x]);return d[0]>0n?1:d[1]<0n?-1:0},s=sign(a);
 check(s!==0&&sign(b)===-s);
 while(b-a>1000000n){let m=(a+b)/2n,t=sign(m);if(t===0)break;if(t===s)a=m;else b=m}
 check(b-a<10n**8n);return [a,b]
}
const plus=([x,y],[u,v])=>[sum(x,u),sum(y,v)],minus=([x,y],[u,v])=>[dif(x,u),dif(y,v)],times=([x,y],[u,v])=>[dif(prod(x,u),prod(y,v)),sum(prod(x,v),prod(y,u))],con=([x,y])=>[x,neg(y)],scale=(p,l)=>p.map(x=>prod(x,l)),N=([x,y])=>sum(sq(x),sq(y));
const origin=[z,z],unit=[o,z],T=[h,prod(h,rt(I(3)))];
const cs=rootIn(x=>dif(prod(x,dif(sum(prod(I(8),sq(x)),prod(I(4),x)),I(4))),o),I(623,1000),I(624,1000));
let w=times(T,T),Z=[cs,rt(dif(o,sq(cs)))],basis=[unit];while(basis.length<6)basis.push(times(Z,basis[basis.length-1]));basis=basis.concat(basis.map(x=>times(x,w)));
const hm=H.P.map(p=>p.reduce((a,v,j)=>plus(a,scale(basis[j],I(v,14))),origin));
const mm=M.P.map(([a,b,c,d])=>[sum(I(a,32),prod(I(b,32),rt(I(33)))),sum(prod(I(c,32),rt(I(3))),prod(I(d,32),rt(I(11))))]);
function grid([a,b]){
 const R=10n**14n,x=(a+b+(a+b<0n?-R:R))/(2n*R);
 check((x-1n)*R<=a&&b<=(x+1n)*R);return Number(x)
}

if(rotations===null){
 const rho=[I(91,96),div(rt(I(935)),I(96))];
 return [hm.map(x=>scale(x,I(2)).map(grid)),mm.map(x=>times(rho,scale(x,I(8,3))).map(grid))]
}
const rho=[I(7,8),div(rt(I(15)),I(8))];
const ph=hm.map(x=>scale(x,I(2)).map(grid));
const pm=rotations.map(([u,v])=>{
 let d=u*u+3*v*v,t=times(rho,[I(u*u-3*v*v,d),prod(I(2*u*v,d),rt(I(3)))]);
 return mm.map(x=>times(t,scale(x,I(8,3))).map(grid))
});
return {ph,pm}
}

function contactCloud(P){
 const [a,b]=geometry({P:P.map(x=>x.slice(0,12))},{P:P.map(x=>x.slice(12))},null);
 const grid=P.map((x,i)=>add(a[i],b[i])),N=P.length;
 const xx=grid.map(p=>p[0]),yy=grid.map(p=>p[1]);
 const E=[],known=new Map(),X=new Map(),abs=x=>x>=0n?x:-x;
 const K=list(N,i=>i).sort((i,j)=>xx[i]-xx[j]);
 for(let t=0;t<N;t++){
  const i=K[t],u=xx[i],v=yy[i];
  for(let w=t+1;w<N;w++){
   const j=K[w],x=xx[j]-u;if(x>10000000004)break;
   const y=yy[j]-v;if(y>10000000004||y< -10000000004)continue;
   check(x>4||Math.abs(y)>4);
   if(Math.abs(x*x+y*y-1e20)>2e11)continue;
   let s=BigInt(x),r=BigInt(y);
   if(abs(s*s+r*r-10n**20n)>8n*(abs(s)+abs(r))+32n)continue;
   const d=sub(P[j],P[i]),h=d.slice(0,12),m=d.slice(12),k=String(d.find(Boolean)>0?d:sc(d,-1));
   if(!known.has(k)){
     const pureH=m.every(x=>!x),pureM=h.every(x=>!x);
     if(pureH){check(dotnorm(h)===49);known.set(k,0)}
     else if(pureM){check(String(norm(m))==="144,0");known.set(k,1)}
     else {
       let l=Math.abs(h[0])===14&&m[0]*7===-16*h[0]&&h.slice(1).concat(m.slice(1)).every(x=>x===0);
       if(!l)X.set(k,1);
       known.set(k,l?2:3)
     }
   }
   E.push([i,j,known.get(k)]);
  }
 }
 return {E,grid,known:[...known],unknown:[...X.keys()]}
}

function audit(g){
 let {pts,edgesH,edgesP,meta}=g,N=pts.length;
 const code=(i,j)=>Math.min(i,j)*N+Math.max(i,j);
 let tags=new Set(edgesH.concat(edgesP).map(([a,b])=>code(a,b)));
 check(tags.size===edgesH.length+edgesP.length);
 let xs=pts.map(p=>p[0]),ys=pts.map(p=>p[1]),K=list(N,i=>i).sort((i,j)=>xs[i]-xs[j]);
 let bad=[],hits=0;
 for(let t=0;t<N;t++){
  let i=K[t],X=xs[i],Y=ys[i];
  for(let k=t+1;k<N;k++){
   let j=K[k],x=xs[j]-X;if(x>10000000005)break;
   let y=Math.abs(ys[j]-Y);if(y>10000000005)continue;
   if(x<=4&&y<=4){if(bad.length<8)bad.push(['coincident',meta[i],meta[j]]);hits++;continue}
   if(Math.abs(x*x+y*y-1e20)>200000000000)continue;
   let z=BigInt(x)**2n+BigInt(y)**2n-10n**20n;
   if(z<0n)z=-z;
   if(z>8n*BigInt(x+y)+32n)continue;
   if(!tags.delete(code(i,j))){if(bad.length<8)bad.push([meta[i],meta[j]]);hits++}
  }
 }
 return {n:N,e:edgesH.length+edgesP.length,h:edgesH.length,p:edgesP.length,hits,bad,missing:tags.size}
}
function validateP(table,PA){
 const tests=edges(PA).concat([[109,218]]);let total=0;
 for(let i=0;i<402;i++){
  let w=table[i];
  check(w.length===402&&w.every((z,j)=>i===j||(0<=z&&z<4&&Number.isInteger(z))));
  for(let [x,y] of tests)if(x!==i&&y!==i){check(w[x]!==w[y]);total++}
 }
 check(total===813200)
}
function checkSAT(name,n,es,pins=[],one=false){
 let X=(v,c)=>4*v+c+1;
 let count=n*(one?7:1)+es.length*4+4*pins.length;
 let s="p cnf "+4*n+" "+count+"\n";
 for(let i=0;i<n;i++){
  s+=list(4,c=>X(i,c)).join(" ")+" 0\n";
  if(one)for(let c=0;c<4;c++)for(let d=0;d<c;d++)s+=-X(i,c)+" "+-X(i,d)+" 0\n";
 }
 for(let [i,j] of es)for(let c=0;c<4;c++)s+=-X(i,c)+" "+-X(j,c)+" 0\n";
 for(let [i,k] of pins)for(let c=0;c<4;c++)s+=(k===c?1:-1)*X(i,c)+" 0\n";
 check(read(name+".cnf")===s,"CNF mismatch "+name)
}

const read=file=>fs.readFileSync(__dirname+"/../"+file,"utf8").replace(/\r\n/g,"\n");
const json=file=>JSON.parse(read(file+".json"));
const same=(a,b)=>check(JSON.stringify(a)===JSON.stringify(b),"inconsistent tables");
const graph=name=>"graphs/"+name+"/"+name;

function checkDrawing(name,n,E,C,rows,tests){
 check(C.length===n&&C.every(k=>Number.isInteger(k)&&k>=0&&k<5));
 let deg=list(n,()=>[0,0]);
 for(const [a,b,t] of E){
  check(a!==b&&C[a]!==C[b]);if(t<2){deg[a][t]++;deg[b][t]++}
 }
 let mixed=deg.flatMap(([a,b],v)=>a&&b?[[v,a,b]]:[]);
 same(mixed,rows.map(row=>row.slice(0,3)));
 const seen=new Set();
 for(let {v,type,colour,fails} of tests){
  check(colour.length===n&&/^[0-3]+$/.test(colour)&&fails.length>0);
  const actual=E.filter(([a,b])=>colour[a]===colour[b]);
  check(actual.every(([a,b,t])=>t===type&&(v===a||v===b)));
  same(actual.map(([a,b])=>[a,b]),fails);
  seen.add(2*v+type)
 }
 check(seen.size===2*mixed.length&&mixed.every(([v])=>seen.has(2*v)&&seen.has(2*v+1)));
 let path=graph(name);
 let edge="p edge "+n+" "+E.length+"\n"+E.map(([a,b])=>"e "+(a+1)+" "+(b+1)).join("\n")+"\n";
 check(read(path+".edge")===edge,"edge mismatch "+name);
 checkSAT(path,n,E);
 console.log(name,n,E.length,mixed.length);
}
{
 const g=json(graph("G1352")),s=contactCloud(g.points);
 check(!s.unknown.length&&s.E.length===7716);
 same(s.E,g.edges);same(s.grid,g.grid1e10);
 checkDrawing("G1352",1352,g.edges,g.colour5,g.junctions,g.incidentTests);
 const A=g.points.slice(0,751).map(x=>x.slice(0,12)),B=json("sat/M/M602");
 check(A.every((x,i)=>g.points[i].slice(12).every(k=>k===0)));
 check(idx(A,zero())===108&&idx(A,sc(one,14))===708);
 checkSAT("sat/H/H751-unequal",751,edges(geom21(A,7)).concat([[108,708]]));
 same([g.points[108],...g.points.slice(751)].map(x=>x.slice(12)),B.M);
 check(g.points.slice(751).every(x=>x.slice(0,12).every(k=>k===0)));
 const M=mgraph(B.M);
 same(B.M[0],Z);same(B.M[1],[32,0,0,0]);same(B.pairs,[[0,1]]);
 M[0].push(1);M[1].push(0);
 check(B.pre.length===3&&B.pre.every(i=>B.pre.every(j=>i===j||M[i].includes(j))));
 checkSAT("sat/M/M602",602,edges(M),B.pre.map((i,k)=>[i,k]));
 same(g.edges.filter(([a,b,t])=>t===2),[[708,751,2]]);
 for(let {pair,colour} of g.linkTests){
  check(colour.length===1352&&/^[0-3]+$/.test(colour));
  same(g.edges.filter(([a,b])=>colour[a]===colour[b]).map(e=>e.slice(0,2)),[pair])
 }
}
function testsP(P){
 const A=mgraph(P);
 validateP(json("sat/P402/P402-deletions"),A);
 A[109].push(218);A[218].push(109);
 const tests=[[1,22,18,20],[0,17,19,21],[34,35,25,129],[22,317,86,286],[22,367,104,276],[20,365,1,18],[20,312,1,18],[12,22,1,20],[22,124,0,139],[32,34,35,33],[1,129,20,18],[68,135,0,134]];
 tests.forEach(([x,y,a,b],k)=>{
  check(A[x].includes(y)&&A[a].includes(b)&&new Set([x,y,a,b]).size===4);
  A[x]=A[x].filter(v=>v!==y);A[y]=A[y].filter(v=>v!==x);
  check([a,b].every(t=>A[x].includes(t)||A[y].includes(t)));
  checkSAT("sat/P402/P402-test-"+(k+1),402,edges(A),[[x,0],[y,0],[a,1],[b,2]],k>=2)
 })
}
const summaries=json("graphs/junction-audit");
let refP,refH;
for(let [i,n] of [4058,4860,5662,6464,7266].entries()){
 const name="HP"+n,g=json(graph(name)),q=i+2;
 const {H,P,base,centers,tips,order,groups,Rlist,rods,edgesH,edgesP,grid1e10:pts}=g;
 if(!i){refP=P;refH=H;testsP(P)}else{same(refP,P);same(refH,H)}
 same(summaries[i],g.entry);
 check(H.length===449&&P.length===402&&centers.length===q&&Rlist.length===q&&rods.length===5+2*q);
 check(g.entry.n===n&&g.entry.k===14+q&&g.entry.edges===edgesH.length+edgesP.length);
 check(g.entry.junctions.length===q+14&&pts.length===n&&idx(H,zero())===228);
 const HA=geom21(H,7),PA=mgraph(P);
 check(edges(HA).length===2198&&edges(PA).length===2032);
 same(P[109],Z);same(P[218],[32,0,0,0]);
 same(HA[228].slice().sort(),order.slice().sort());
 const {ph,pm}=geometry({P:H},{P},Rlist);
 check(base[228]===-1&&base.length===449);
 base.forEach((v,j)=>{if(j!==228)same(pts[v],ph[j])});
 centers.forEach((v,k)=>same(pts[v],pm[k][218]));
 const h=edges(HA).filter(e=>!e.includes(228)).map(([a,b])=>[base[a],base[b]]);
 let p=[],all=new Set(base.filter(v=>v>=0).concat(centers));
 for(let {ids,dir} of rods){
  check(ids.length===402&&new Set(ids).size===402);
  ids.forEach((v,j)=>{same(pts[v],add(pts[ids[109]],pm[dir][j]));all.add(v)});
  for(let [a,b] of edges(PA))p.push([ids[a],ids[b]])
 }
 check(all.size===n);
 order.forEach((v,j)=>{
  const r=rods[j];check(r.ids[109]===base[v]&&r.ids[218]===tips[j]&&r.dir===groups[j]);
  h.push([tips[j],centers[groups[j]]])
 });
 for(let k=0;k<q-1;k++){
  const a=rods[7+2*k],b=rods[8+2*k];
  check(a.ids[109]===centers[k]&&b.ids[109]===centers[k+1]&&a.ids[218]===b.ids[218]);
  check(a.dir===k+1&&b.dir===k)
 }
 same(h,edgesH);same(p,edgesP);
 const r=audit({pts,edgesH,edgesP,meta:pts});check(!r.hits&&!r.missing);
 const E=h.map(x=>[...x,0]).concat(p.map(x=>[...x,1]));
 checkDrawing(name,n,E,g.proper5,g.entry.junctions,g.incidentTests);
 const orig=H.map(x=>paint(x,1012,3387)),perm=H.map(x=>idx(H,mul(x,root(1,0))));
 check(!perm.includes(-1)&&new Set(perm).size===449);
 check(edges(HA).every(([a,b])=>a===228||b===228||orig[a]!==orig[b]));
 for(let k=0;k<q-1;k++)check(order.every((v,j)=>orig[v]!== (groups[j]<=k?3:1)));
 const covered=new Set();
 for(let k=0;k<7;k++){
  const c=[];orig.forEach((x,j)=>c[perm[j]]=x);c[228]=1;
  const bad=edges(HA).filter(([a,b])=>c[a]===c[b]);check(bad.length===1&&bad[0].includes(228));
  covered.add(bad[0].find(x=>x!==228));c.forEach((x,j)=>orig[j]=x)
 }
 check(order.every(v=>covered.has(v)));
}
