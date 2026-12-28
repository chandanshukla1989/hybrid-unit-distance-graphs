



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

if(rotations===null) {
 const r=[I(119,128),prod(I(3,128),rt(I(247)))];
 return [mm.map(x=>scale(x,I(8,3)).map(grid)),mm.map(x=>times(r,scale(x,I(8,3))).map(grid))]
}
const rho=[I(7,8),div(rt(I(15)),I(8))];
const ph=hm.map(x=>scale(x,I(2)).map(grid));
const pm=rotations.map(([u,v])=>{
 let d=u*u+3*v*v,t=times(rho,[I(u*u-3*v*v,d),prod(I(2*u*v,d),rt(I(3)))]);
 return mm.map(x=>times(t,scale(x,I(8,3))).map(grid))
});
return {ph,pm}
}

const Rlist=[[1,0],[101,37],[137,231],[701,-407],[911,113],[307,-521],[727,223]];



function outputSAT(name,n,es,pins=[],one=false,proof=null){
 let X=(v,c)=>4*v+c+1;
 let count=n*(one?7:1)+es.length*4+4*pins.length;
 let s="p cnf "+4*n+" "+count+"\n";
 for(let i=0;i<n;i++){
  s+=list(4,c=>X(i,c)).join(" ")+" 0\n";
  if(one)for(let c=0;c<4;c++)for(let d=0;d<c;d++)s+=-X(i,c)+" "+-X(i,d)+" 0\n";
 }
 for(let [i,j] of es)for(let c=0;c<4;c++)s+=-X(i,c)+" "+-X(j,c)+" 0\n";
 for(let [i,k] of pins)for(let c=0;c<4;c++)s+=(k===c?1:-1)*X(i,c)+" 0\n";
 fs.writeFileSync(name+".cnf",s);
 if(proof)fs.writeFileSync(name+".drat",proof.map(line=>line.map(x=>((x&1)?-1:1)*(1+(x>>1))).join(" ")+" 0\n").join("")+"0\n")
}
function outputGraph(name,n,es){
 fs.writeFileSync(name+".edge","p edge "+n+" "+es.length+"\n"+es.map(([i,j])=>"e "+(i+1)+" "+(j+1)).join("\n")+"\n");
 outputSAT(name,n,es)
}




const readRows=(s,k)=>{
 let abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
 check(s.length%k===0);
 return list(s.length/k,i=>list(k,j=>{let x=abc.indexOf(s[i*k+j]);check(x>=0);return x-32}))
};
const H449=readRows("fekjihhbjkeffekcihhbjdefggngggkhlifjggngggkhlimjabjdefgggggghbjdefgZggggabcdefgZggggikmhjejfiehdikmojljfilhkikmhjljfiehkbdfhcejfilhkbdfhcecYbeadbdfacejfiehkcfiehdfedcbacfiehdfekciacfiehdfedciacfieadfedcbajfilhkmekjihjfilhdmekjihcfiehkfekjihcfiehkfekcihcfiehdfekjihcfiehdfekcihjfiehkmekjihjfiehkmekcihjfiehdmekjihjfiehdmekcihcfiehkfedcihcfiehdfedcihjfilhkmekjiojfiehkmekjiokhlimjidmhjedhlifjikmojldhlifjikmhjldhlifjbdfhcedhlifjbdfacekhlifjpkmojlkhlifjpkmhjlkhlimjidfhjekhlifjidfhcekhlifjidfacekhlimjidmhjlkhlimjidfhjldaeifcidfhcedheifcidfhcedaebfcidfacedaeifcidfhjedaebfcidfhjedaebfcidfajedaebYcidfhcedaebYcidfaceljomkiljomkiljomkiechfdbljofkiljofkiljomkpljomkpejhmkiljhmkiejhfkiljhfkiejhfdiljhfdiechfdbljomkiechfdiechfdbechfkbechfkbechfdbechfdbechfdbecafdbechYdbechYdbechfkiechfkiechfdiechfdiechfdbechfdilchfkilchfkilchfdilchfdiejhfkiechfkiejhfdiechfdiechfdiecafdiechfdiechfkifekjihhijkefflkjihhijkefflkjihhijdeffekcihhijdefflkcihhijdeffekjihhijklffekjbhhijkefflkjihhijklfmlkjihoijklffekcbhhijdeffekjihabjdeffekjihhijklmfekjihabcdefmekjihoijklmmekjihhbcdefflkjiohijklmflkjihhijklmYedcbaabcdeYfedcbahbcdeYfedjihhbckeffedjihhbcdeffedcihhbcdefYXdcbaabcdeffXdcbahbcdefYedcbhabcdefYedcbaabcdeffedcbhhbcdeffedcbahbcdefnnnnnnkhlifjggngggdhlifjZgggggdheifcggggggkheifcgggggZkheifcZgggggdhlifjggggngkhlimjggggggkhlifjggggngdaebfcggggggdaebYcgggggnkheifjggggngkheimjggggggkheifjgggnggdaeifcgZggggkhlimjgZggggdaeifcggggggkhlimjggggggdaeifcggggggdaebfcggggZgdaebYcggggggkheimjggggZgkheifjgggZggdaebfcZZZZZZdaebYcZZZZZZdaebfchijklfgggggZhijkefgggggZhijklmnnnnnnhijklfnnnnnnhijklmgggggghijkemggggZghijklfgggggghijkefggggZgoijklmnggggghpjklmgggggghijdlfgggggghijdlfgggZgghijdefggggZghijkemgggggghijklfggggnghijkefgggngghijkefgggggghbjdefggnggghijdefggnggghbjdefgggggghijdemgggggghijdlfggggnghijdefgggggghijdefgggZgghijklmgggggnhijkemgggggnabcdeYgggggZabcdefggggggabcdeYggggggabcdefZZZZZZabcdeYZZZZZZhbcdefngggggaicdefggggggabcdXYgggggghbcdefgZggggikmojljmilhkikmhjljmilhkikmhjljmiehkikmhjlcfiehdikmhjecfiehdikmhjlcfiehkbdfhjecfiehdbdfhcecfieadidfhjejfilhdidfhjejfiehdikfhjejfiehdbdfhjecfbehdbdfhcecfbeadidfhjejfbehdikfhjejfbehdbdfacecfieadbdfacecfbeadbdfhcecfiehdidfhcejfilhdidfhcejfiehdbdfacecfiehdidfacejfiehdidfhjljfilhkidfhjljfiehkidfhjejfilhkikfhjljfiehkidfhcejfilhkidfhcecYbeadbdfacecfiehkidfacejfiehkjfilhkmlkjihjfilhdmlkjihjmilhkmlkjihcfiehdflkjihcfiehdYedcbajfiehkmlkjihjfiehdmlkjihjfiehdfedcbajmiehkmlkjihjfiehdfekciacfieadflkjihcfiehdYedciacfieadYedcbajfiehdfedciajfilhkmlkqiojfilhkmlkjiojfilhkfedjbhjfilhkfedcbhjmilhkmlkqiojmilhkmlkjiojmilokfedjihjmilhkfedjbhjmilhkfedcbhjfiehkmlkjiojfiehkfedcbhjmiehkmlkjiojmiehkfedcbhjfilhkfekjihjfilhdfekjihjfilhkfedjihjmilhkfedjihjfiehkfekjihjfiehkfekcihjfiehdfekjihjfiehdfekcihjfiehkfedcihjfiehdfedcihcfbehdfedcbacfbehdfedciacfbeadfedcbacYbeadfedjbhcYbeadfedcbhcfbehdfedjihcfbehdfedcihcfbeadfedjbhcfbeadfedcbhcYbeadfedjihcfbeadfedjihkhlimjikmhjekolimjikmhjekhlimjikfhjekolimjikfhjekhlimjikmhjlkolimjikmhjlkolimjikfhjlkhlifjikmojlkhlifjikmhjlkhlifjbdfacedheifcikfhcedheifcikfhjedhebfcikmhjedhebfcbdfacXdhebfcikfhjedhebfcbdYacXdaeifcbdfhcedheifjikmojldheifjikmhjldheifjbdfhcedheifcbdfhcekheimjidfhjekheifjidfhcekheifcidfhcedheifjikfojldheifjikfhjldheifjbdYhcedheifjbdYacedaebfcbdfhcedaebfcbdfacedhebfjikmhjldhebfjbdfacedhebfcbdfacedhebfjikfhjldhebfcikfhjldhebfjbdYacedhebfcbdYacedaeifcbdfhjedheifcbdfhjekheifjidfhjekheifcidfhjedaebfcbdfhjedaebfcbdfajedaebYcbdfhcedaebYcbdfacekheimjidfhjlkheifjidfhclkheifjidfhjlechfdbejhfdbejhfdiejhfdbejhfkbejhfkbejhfdbejhfdbejhfkiejhfdiljhfkiljhfdiljhmkiljomkiejhmkiejhmkiejhmdiejhmdiljhmkiljhmkiljhmkiljhfkiljhmdiljhmdiljhmkiecafdbechfkiejhfkiechfdiejhfdiejhfkiejhmkiejhfkiejhfkiejhfdiejhfdiejhfdbejhfdiljhfkiljhmkiljhfkiljhfkiljhfdiljhfdiljhfkiecaYdbejhfdiejhfkiljhfdiljhfkiljhmkpljhmkpecafdbechfdbXcafdbXcafdbecafdbljhmkiecafdbecafdbecafdbecaYdbXcaYdbXcaYdbecaYdbecafdbecaYdbecaYdbecafdiechfdiecafdiecafdiecafdbecafdiflkjihaijdefmlkjphhijklfmlkjihhijkefmlkjihhijdefflkjihhpjklmmlkjihopjklmmlkjihhicdefmlkjihhijklfmlkjpohijklmmlkjiohijkemmlkjiohijklmfldjihhicdeffedcihhicdeffldcihhicdeffedjihhijklffedjbhhijkeffedjiahijklffedjbahijkeffedjihhicklffedjbhhickeffedcbhhijdeffedciahijklffedciahijdlffedcbahijkeffedcbahijdeffedcbaabcdXYfedcihhicdlffedcbhhicdeffedcbahicdeffedjihhijklmfedjihabcdefmedjihhbcdeffedcihhijklmfedcihhijdlmfedcbhhijdemfedcihabcdeffedcbhabcdXffedcbhabcdefnnnnnnkolimjgggnggdheifcggggggkolimjggggggdheifcggggggdhebfcgggggZdhebfcngggggkheifcgnggggkolimjgnggggdheifcgnggggdhebfcgggnggdheifjggggggdhlifjngggggkhlifjgggggndheifjgggggndhebfjggggggdheifjggggggdhebfjngggggkheifjgggZggdhebfjZZZZZZdhebfcggZgggkheimjhijklmZgggggoijklmnnnnnnoijklmggggggoijklfggggggaicdefgngggghicdlfgggggghbckefgggggghickefgggngghickefgggggghickefggZgggabcdefZggggghbcdefggggggaicdefZggggghicdefgggggghicdefgggZgghbcdefggZggghicdefggZgggikfhjljmilhkikfhjljmiehkikfhjejmilhkidfhjecfbehdidfhcecfbeadikfhjljmilokikfhjejmilokikfhcejmilhkikfhjlcfbehdikfhjecfbehdikfhcecfbeadbdYacecfbeadbdYacecfbehdjmilokflkjihjmilokfldjihjmilhkfldjbhjmilhkflkjihjmilhkfldjihcfbehdflkjihcfbehdYedcbajfbehdfedcbacfbehdfldjihcfbeadfldjbhcfbehdYeWcbacfbeadflkjihcfbehdYedciacfbeadYedcbajfbehdfedciacfbeadfldjihcfbeadYeWcbajfbehdfedcihdheifcbkfhcekheimjikfhjekheifjikfhcekheifcikfhcedheifcbkfhjekheifcikfhjekheimjikfhjlkheifjikfhclkheifjikfhjlljhmkiejhmkiljhfkiejhfkiejafdbejafdbejafdiejafdifldjihaicdefmldjihhicdefggZgggdheifjhicdefgngggg",12);
H449.splice(228,0,zero());
const rawP=readRows("ggggagegkgggYgggigigWgegYgcgcgggcgcgegegigegsgggUgkgmgmgOgegagmgUgYgUgggggYgagagmgegmgagggkgaiggdhdjgeegdfhdmeggXhhdjfjdUiegdhjdmgigUgcgagigggcgsgkgOgmgsgYgggUgygagagqguggiTflfnfnhMgeeThXfSggehhXhZhZfogeinhZhhflhuggeThlhnhnfMgeiTfXhSggihfXfZfZhogeenfZfhhlfigkeThdhbhjfYgaiZhfhffbhegcihffflfdhcgienfhfVhhfigciffhfnffhYgielfjfThffegkeVhbhZhhfcgaibhdhhfdhVhdfkgaifhZhlfhhZfjfnfjhfflfThbfbhZhZhdfhhbhhfhhogieThhhSgciZhjhYgeihfbfiggenfdfogmeNhfhbhnfSgYiffXhlfZhtfffVhlfogaitfhhSgkelfnfNhdfYgmeVhXhigYigiigXfdjdhhjaecgdffjdfdddhfdjffdjhhdXhfjgiegjhfjaeggjfhjXffdgeigXhddaicgRffjdhljXfhjdfZdjhddjfbdXhjjmicgdfjjphhjUeigjfljRfddXhZdgiagdhbdQgckYikiWgekieaeeeaioececikeiiaiieiiqgekYekeSiaeWgicciYikgckWiiiYgckkeceieaiigicqeeeYikeeiaikegicekeYgkcWieeiieicegikggkYegeWgeceeiecggccicieieeegekeiiicggkceceegecieeecigeYigiYgYkWieiegakkegecgkcqeieigmcQiciYicikeciieieqeeioekeQigeSiaiWiiethfhVflhogmibfnhSgYeTfhffhXfYgaenhdhlhZfigkithhfSgkiNfdhYgmiTffhigYebfZfnhffogaefhlhrhhhTfjhPfdfWgYelhfhnhbfegkirhffWgkinhlhcgmiTfZfVfhhegYeZfbflhdfhhjhphdjpfjjRfhdgemgXfjdaiYgRhhjgimgRfbjaeYgaikgTfdfbfjhZffffhbfegcehhfhcgiiYgiiZfhhbfdfhhdfigcefhhhnhjfTfbhZfdhhhhfogiiSgceYgeeiggilhlfQgeiVfZhWggiffZfbfbhkgeefhjfqggeVhjhlhbhffjhqggiVfjflflhQgeebflfVhZfWggebhbfkgeikgiiWgcebfhfcgeefhdheggilhhfVfdhbffhffdffhffbhhhpffjmekgdfldUiagdhZjjhldRhdjXfZjmecgpfhdUiigjhhhXffhggiiXfdfdfhhagcedfffdhdfggeedhfhjhffaggijhjfUgeidhjhXfbhdfbfdfdhjfdfdhhfmggeXhhhjhdhmggiXfhfjfjhUgeedfjfXhbfaggedhbhggeieggecgeifffhbhffWgcilfffkgieVhfhhfjfZhbhjffhjfhfXhffggieXhdhagcitfjfPhjfegYirfbhcgmetfdhrflfegoePhZhThjfcgWinfbhrffhWgkenflfPhffThZhrfhfkgmePhdhWgYihfZh",4);
const P=rawP.map(p=>sub(p,rawP[109]));




const mk=(f,n)=>list(n,f);
const verify=(A,c)=>valid(A,c,4);
function rnd(key) {
  return ()=>{key=(Math.imul(1664525,key)+1013904223)>>>0;return key/4294967296};
}
// CDCL with first-UIP learning. Literals 2v, 2v+1 are +/- variable v.

function fast(A,K=4,lim=5e4,key=123,pre=[],onehot=false,options={}){
let {trace=false,decay=.95,cap=4500,minimize=true,fix=0}=options;
let proof=[],learnt=[],epoch=0; const n=A.length,N=n*K,neg=x=>x^1,r=rnd(key),L=2*N;
let w=Array.from({length:L},()=>[]),bin=Array.from({length:L},()=>[]),vals=new Int8Array(L),phase=new Uint8Array(N),activity=new Float64Array(N),lvl=new Int32Array(N),why=new Array(N),tr=[],head=0,beg=[0],seen=new Uint8Array(N),inc=1;

function push(l,c){if(vals[l])return vals[l]>0;let v=l>>1;vals[l]=1;vals[l^1]=-1;tr.push(l);lvl[v]=beg.length-1;why[v]=c;phase[v]=l&1;return true}
function clause(c){if(c.length==2){bin[c[0]^1].push(c);bin[c[1]^1].push(c)}else if(c.length>2){w[c[0]^1].push(c);w[c[1]^1].push(c)}}
for(let i=0;i<n;i++){
let p=mk(k=>2*(i*K+k),K);clause(p);
for(let j=0;j<K;j++){
activity[i*K+j]=A[i].length+0.3*r();
if(onehot)for(let k=0;k<j;k++)clause([p[j]^1,p[k]^1]);
for(let t of A[i])if(t<i)clause([p[j]^1,2*(t*K+j)+1])
}}
if(!pre.length){let v=0;for(let i=1;i<n;i++)if(A[i].length>A[v].length)v=i;
let [u,t]=[-1,-1],best=-1;for(let i of A[v])for(let j of A[v])if(A[i].includes(j)&&A[i].length+A[j].length>best){u=i;t=j;best=A[i].length+A[j].length}
pre=[[v,0]];if(u>=0)pre.push([u,1],[t,2]);else if(A[v].length)pre.push([A[v][0],1])}
for(let [i,k] of pre){for(let j=0;j<K;j++)if(!push(2*(i*K+j)+(j!=k),null))return {success:false,conf:0}}
const heap=new Int32Array(N+2),pos=new Int32Array(N).fill(0);
let hsize=0;
function upward(v){
 let a=pos[v]||( ++hsize );while(a>1&&activity[heap[a>>1]]<activity[v]){heap[a]=heap[a>>1];pos[heap[a]]=a;a>>=1}
 heap[a]=v;pos[v]=a;
}
function top(){let v=heap[1],l=heap[hsize--],i=1;pos[v]=0;
 if(hsize){while(2*i<=hsize){let j=2*i;if(j<hsize&&activity[heap[j+1]]>activity[heap[j]])j++;if(activity[l]>=activity[heap[j]])break;heap[i]=heap[j];pos[heap[i]]=i;i=j}
 heap[i]=l;pos[l]=i}
 return v}
for(let i=0;i<N;i++)upward(i);
function clean(){
 let cutoff=conf-cap;
 if(learnt.length<cap*2)return;
 let keep=[];
 for(let c of learnt){if(c.length>5&&c.atime<cutoff&&c.lbd>3)c.gone=true;else keep.push(c)}
 for(let j=0;j<L;j++)if(w[j].length)w[j]=w[j].filter(c=>!c.gone);
 learnt=keep
}
function propagate(){
while(head<tr.length){
let p=tr[head++],f=p^1;
for(let c of bin[p]){let l=c[0]==f?c[1]:c[0];if(!push(l,c))return c}
let a=w[p];
for(let i=0;i<a.length;i++){let c=a[i];if(c[0]==f){c[0]=c[1];c[1]=f}if(vals[c[0]]>0)continue;
let j=2;while(j<c.length&&vals[c[j]]<0)j++;
if(j<c.length){let q=c[j];c[j]=f;c[1]=q;w[q^1].push(c);a[i--]=a[a.length-1];a.pop()}
else if(!push(c[0],c))return c;
}
}return null}
function backtrack(to){if(beg.length<=to+1)return;let cut=beg[to+1];while(tr.length>cut){let l=tr.pop();upward(l>>1);vals[l]=vals[l^1]=0}head=cut;beg.length=to+1}
let conf=0,dec=0,rest=0,next=150,len=0;
for(;;){
let conflict=propagate();
if(conflict){
if(beg.length==1)return {success:false,conf,dec,proof,avg:len/conf};
if(++conf>lim)return {success:null,conf,dec,avg:len/conf};
let p=-1,idx=tr.length,ct=0,d=beg.length-1,lr=[-1],mx=0;
do{
if(!conflict)throw Error('bad');if(conflict.atime)conflict.atime=conf;
for(let lit of conflict){
let v=lit>>1;if((p>>1)==v||seen[v]||lvl[v]==0)continue;
activity[v]+=inc;if(pos[v])upward(v);seen[v]=1;
if(lvl[v]==d)ct++;
else {lr.push(lit);if(lvl[v]>mx){mx=lvl[v];lr[lr.length-1]=lr[1];lr[1]=lit}}
}
do{p=tr[--idx];if(idx<0)throw Error('oops')}while(!seen[p>>1]);
conflict=why[p>>1];seen[p>>1]=0;ct--;
}while(ct>0);
lr[0]=p^1;seen[p>>1]=1;
if(minimize){
let short=[lr[0]];
for(let j=1;j<lr.length;j++){
 let v=lr[j]>>1,c=why[v],ok=!!c;
 if(c)for(let z of c)if(!seen[z>>1]&&lvl[z>>1]){ok=false;break}
 if(!ok)short.push(lr[j]);
}
if(short.length!=lr.length){
 for(let i=0;i<lr.length;i++)seen[lr[i]>>1]=0;lr=short;mx=0;
 for(let j=1;j<lr.length;j++){let l=lvl[lr[j]>>1];if(l>mx){mx=l;let z=lr[j];lr[j]=lr[1];lr[1]=z}}
}}
for(let q of lr)seen[q>>1]=0;
if(trace)proof.push(lr.slice());
if(lr.length>5){lr.atime=conf;lr.lbd=new Set(lr.map(a=>lvl[a>>1])).size;learnt.push(lr)}
inc/=decay;if(inc>1e90){inc*=1e-90;for(let v=0;v<N;v++)activity[v]*=1e-90}
backtrack(mx);clause(lr);push(lr[0],lr);len+=lr.length;
}else{
if(conf>=next){rest++;next=conf+(fix||60+40*(rest%8));backtrack(0);if(rest%10==0)clean();continue}
let v=-1;
while(hsize){let t=top();if(!vals[2*t]){v=t;break}}
if(v<0){let c=mk(i=>{for(let k=0;k<K;k++)if(vals[2*(i*K+k)]>0)return k;return -1},n);if(!verify(A,c))throw Error("wrong");return {success:true,c,conf,dec}}
beg.push(tr.length);dec++;push(v*2+phase[v],null)
}
}}

// Check the clauses needed for the last conflict by reverse unit propagation.

function triFix(A){
let v=0;for(let i=1;i<A.length;i++)if(A[i].length>A[v].length)v=i;
let [u,t]=[-1,-1],best=-1;for(let i of A[v])for(let j of A[v])if(A[i].includes(j)&&A[i].length+A[j].length>best){u=i;t=j;best=A[i].length+A[j].length}
return [v,u,t]}
function checktrim(A,proof,pre=triFix(A),onehot=false,ink=pre.map((x,i)=>i)){
let n=A.length,L=8*n,CE=[],B=Array.from({length:L},()=>[]),W=Array.from({length:L},()=>[]),units=[];
function clause(c){let h=CE.length;CE.push(c);
if(c.length==1)units.push(h);
else if(c.length==2){B[c[0]^1].push(h);B[c[1]^1].push(h)}
else if(c.length>2){W[c[0]^1].push(h);W[c[1]^1].push(h)}
}
for(let i=0;i<n;i++){
clause([8*i,8*i+2,8*i+4,8*i+6]);
for(let j of A[i])if(j<i)for(let k=0;k<4;k++)clause([8*i+2*k+1,8*j+2*k+1]);
if(onehot)for(let a=0;a<4;a++)for(let b=0;b<a;b++)clause([8*i+2*a+1,8*i+2*b+1]);
}
pre.forEach((i,k)=>{for(let j=0;j<4;j++)clause([8*i+2*j+(j!=ink[k])])});
let base=CE.length;
for(let c of proof)clause(c);
CE.push([]);
let used=new Uint8Array(CE.length),touched=new Uint8Array(n),v=new Int8Array(L),why=new Int32Array(L),trail=new Int32Array(L),tail=0,head=0,stack=[],runs=0;
used[used.length-1]=1;
function set(x,id){
 if(v[x])return v[x]==1;
 trail[tail++]=x;v[x]=1;v[x^1]=-1;why[x]=id;return true
}
function propagate(limit){
 for(let h of units){if(h>=limit)break;if(!set(CE[h][0],h))return h}
 while(head<tail){let lit=trail[head++],f=lit^1;
 let bs=B[lit];for(let i=0;i<bs.length;i++){let h=bs[i];if(h>=limit)break;let c=CE[h];if(!set(c[0]^c[1]^f,h))return h}
 let ws=W[lit];for(let i=0;i<ws.length;i++){
 let h=ws[i];if(h>=limit){ws[i--]=ws[ws.length-1];ws.pop();continue}
 let c=CE[h];if(c[0]==f){c[0]=c[1];c[1]=f}
 if(v[c[0]]>0)continue;let j=2;while(j<c.length&&v[c[j]]<0)j++;
 if(j<c.length){c[1]=c[j];c[j]=f;W[c[1]^1].push(h);ws[i--]=ws[ws.length-1];ws.pop()}
 else if(!set(c[0],h))return h
 }}
 return -1
}
let done=new Int32Array(CE.length);
for(let h=CE.length-1;h>=base;h--){
 if(!used[h])continue;runs++;
 while(tail){let x=trail[--tail];v[x]=v[x^1]=0}head=0;
 for(let x of CE[h])if(!set(x^1,-1))throw Error('tautology');
 let conflict=propagate(h);
 if(conflict<0)throw Error("not RUP "+(h-base)+" "+runs);
 stack.push(conflict);
 while(stack.length){let i=stack.pop();if(done[i]==h)continue;done[i]=h;used[i]=1;
 let c=CE[i];for(let j=0;j<c.length;j++){let x=c[j];touched[x>>3]=1;
 if(v[x]<0&&why[x^1]>=0)stack.push(why[x^1])}
 }
}
pre.forEach(i=>touched[i]=1);
let keep=mk(i=>i,n).filter(i=>touched[i]);
return {keep,runs,proof:proof.filter((c,i)=>used[base+i]),pre}
}






const cuts=[[1,22],[0,17],[34,35],[22,317],[22,367],[20,365],[20,312],[12,22],[22,124],[32,34],[1,129],[68,135]];
const Q=mgraph(P);check(edges(Q).length===2032);
Q[109].push(218);Q[218].push(109);
function verifyCut(s){
 let [i,j]=cuts[s];check(Q[i].includes(j)&&![109,218].includes(i)&&![109,218].includes(j));
 Q[i]=Q[i].filter(x=>x!==j);Q[j]=Q[j].filter(x=>x!==i);
 const N=[...new Set(Q[i].concat(Q[j]))];let a=-1,b=-1,best=-1;
 if(s<6){
  for(let x of N)for(let y of Q[x])if(N.includes(y)&&Q[x].length+Q[y].length>best){best=Q[x].length+Q[y].length;a=x;b=y}
 }else{
  N.sort((x,y)=>Q[y].length-Q[x].length);a=N[0];b=N.find(x=>Q[a].includes(x))
 }
 check(Q[a].includes(b)&&N.includes(a)&&N.includes(b));
 const vv=[i,j,a,b],cc=[0,0,1,2],pin=vv.map((x,t)=>[x,cc[t]]),one=s>=2;
 let r=fast(Q,4,29000,s<2?911:s<6?7111:1293,pin,one,{trace:true,cap:s<2?5200:5000});
 check(r.success===false,"No refutation at step "+s);
 let z=checktrim(Q,r.proof,vv,one,cc);
 outputSAT("P402-test-"+(s+1),402,edges(Q),pin,one,z.proof);
 console.log(s+1,i,j,a,b,r.conf,z.runs);
 return [i,j,a,b,r.conf,z.runs]
}

if(!process.argv.includes("--geometry-only"))for(let t=0;t<cuts.length;t++)verifyCut(t);



function unpackP(data){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",seq=[];
 for(let x of data){let w=alpha.indexOf(x);check(w>=0);seq.push(w>>4,(w>>2)&3,w&3)}
 check(seq.length===402*402);
 return list(402,i=>list(402,j=>i===j?-1:seq[402*i+j]))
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
let encodedP="";


encodedP+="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";


encodedP+="w48q8r4wiJyZy4VwUnzOOssnycnCVMPuJdkxRV6I68+IiVQU3vLyOKQMZ9wVSwly81yFERVKvNmOcp8pzS5pc1Um5VVES+Y4vOPqfJvKJlLKOexchrIkfXxbgFnJy/HHh+Bm+BY/j/Hx8fgBsfscZuGFn/H3HFvTG8WbL4BiBuiIZ4fdfxDhboa4JsYFvYWZsW+iGscVsqIiZgJ5GH3/bxReghbooYSGZ4gYVvG3YIc918yONsYYYrS9Fg9o9paPVj+dGmtoba2r2NrURAREQi+Nio/ANWjzrfq2jo0bdRgmDvfm2tLE6bStjxP03YY9EQkg9RC9/Tay+PD+9hRKzuG2mtob7RLElg132jrb3UEjD1EsQ07o6nVo/9FLS9Fg9o9paPVj+dGmtoba2r2xoURAREQi+Ni4/ANWjzrfq2jo0bdRgWDvfm2tLEabStjxP03YY9EQkg9RC9/Tay+PT+9hRKzuG2mtob7SLElg132jrb3UEjD1EsQ07o6mVo/9FLRoIEfrxrgFnJycH1m+Bn+Bb8r/Hx8fiNsfccZ+GFv+H7HGvbG8WbL4hqJuiEjwfcf5hRYoa4BuYEfYdZsW+gBscVsKIBRIJ5GH79rxjeghboYUqEZIivVvG/44eP58aGNAYWZbR0MHynxqezBsEwwd6wb6nq2tIZwZ8q+6YScb8UlzB/KcmGhjHYZ+fnIdgW8qfEqCfhhrxnwUGysISspd4FdzB7C4Z1EBR4PurKcZ8ayewRfL5/FHd0ycZyH+sod6HKicRdzAb2Tca7ynxpYwVsCxoba2B/rXRERNoa+hlycT7AegtwX/rYrGvnG4BftBtbGdR0tCtstB7Qvse8G2sAcF3bR6dwB+igcFELrel8prYbGvtHGgvvH4mvLeEF1ssAXoxywr5yy8p2PHRoIEfrxrgFnJycH1m+Bn+Bb9o/Hx8fiNsfccZ+GFv+H7HGvbG8WbL4hqJuiEjwfcf5hRYoa4BuYEfYdZsW+gBscVsKIBRMJ5GH79rxjeghboYUqEZIirVvG/44eP58aGNAYaZbiIAXxY9Z8sXJ4BFb4vW68W8fHKMW8W+xzxjbMaqgVvFsY8vsWwW8gcq+MJ/aQHaxvPviFYgUJuvFtsWdAWygVoxr7KICSLbdbFvePWxSthQL1gUESIijX5W+vbTyL2ugRSQxk2TTaI9o9paPVj+NPbaE9soURHRBPa2tqKjUI/SvSPUBrfo2jo2b9Qh+NatFBGJuq+h5KfMTQD1GjPT1EqtKSM9C+vTFHLrSFDprfT2ht02vQg1H2B7S31Gjj3ELNJPo5NPCpK42B5AB9vp6mHlcwZnvn8AnmR5578np53mdme+ZZ0DDnefvlnnbGUOdfqBo52AA7Ze++ZjQBgD5BmeMfc+d1AeoAOMwsAAABKJ8mfb5b53egofgBy4ARICfd9Gea6eZ1+YGKAKewDCJAD555amAGsKA51+cw5nogAAICAABZux3fnmrdmuNfvdnnZm0AAddecea5+dPnmXO5mAAgADgHmeBJntxAeZt9wO9+9nvUq3553lvup3VGsx0Z24+eZkuZ73jBECACR27CZmaSTaI+k9pSPVj+NLbaEtsoURHRBDaCtqOjUI/SvSPUBrfo2jk2b9Qh+NSFRRKJupuh6KfJjQj9mjPT1EudKSM9A+vbF37rSFDprbS2ht02vQo1D2h7S31Gjj3ELNNPoJNODpK42DnMZ5555mICs6ZfObZ91vgAAAOcXW56bmXbvmrcIAFvu9n15jWMNlqZkgwSSeu6r1vXsQ2RCD6uPABZIsZmIAN98OAANvnVf9vuXl9upnoRtx0z1vnkALiyAFeCZC9eRLeaat3C8915555mMNj6Z221rbbWr29rUAEAEVi9NmZPANSi1vvp2l4wW8dlSvHW629AAbJaV12LM44YzEWli8RG8Pdaw9/O+9gAKzqX22tpb7WLVus126lvn0MIjDDFc007pemVou8FaQWvM9rxpwAXJy98dvrxy8R8vr0SARGzoVtsYFih+LfGvo2vQG0WNPsgPcY8dQbRn6PvisGt2IBmiPMWZgWFb44d3fcvhRIbi98uvLxxehHG41kavHh1W6AgVvCfW7r2vXiEWnABFAB9r56qHFTwZrvnUgnmp55o9ro51mdme+6x0AnnefflnnYmU8dQqNox2IA7a9++ZjQQAAZjmePXc9dFMeIAOezDAAABK5/mfZ9p53SIoRgA24ARICe91Oea6+d3eYmKcSewDTbYU9o9pSP9j+NPba2xtrURERNPaGtqKRUo/SvSP0Brfo2ho2b9RhtNSvDRGNuu+l6arMhQj1GjPf1KItKSM9A+vZFAPrSFTprfbGttk2vQp1D2hrT38Gjj/ELNKPoZNPSpK42TcabynxpcwVsCxoYaGhvrXRESN4ayhqysX7AegfwX/KYrGvnGYZTsCha1dc3tChih57QbsfsBmswcV3zB6ezB/ioYFHLre18poYaGvtHGgfLH8mjIeHF2ssBX4xxwr5xycp6PGCUfvbb5b6EXh47Oefn55+Zefn8AgAM/iVLuaFAJ+ifl3q+vYU6U3g/Cl+eaXIA1P6vfTJEdUwlM4vgUROUlz6wWFzWfgAKRq9eefn5ZeJ/mkXOSvp58UMhBBMkcU7j1u/omUP6DnHZ5555mACc6YfObZ++vggAAOfX2B65mXbgmYcIEenudl+ZjUMdveZkgwQQde+51HpsQedsD6ePABZ7sZmIAN9wOAAfflUfevuX5+upmoRtxw5+nnkA7iwAEeyZyflx7eaZszRIzX609pSs9j2BPRKvWaM6ytraPaSiy6beTYPSqs9D2vq0ts0baSgQjSvXPEQHazUttoMUfUFOjPdjdRCUSM9I9LZEzBRLxRrrfdPaKSPtQNFAE0RLOjVK2yj7R6l2tjRRAxNGC7gB6Xl5twCc7pwt5lePeriAADuQAA7tB37guUdueHpe55ewPmdy5F5Xp63AWBC6e1nukAfuABxnBmlzDcnQnsG3iF5XXu3WZ57V5eanGbSnB4L57CV5cGangjzDyANx2ni5W0iJADx5xZtwysKw8O57nV535ecm8WeXP3nlmbAK64A3Fs5594LkW9lYuucb8asCWwne+3AZwLZ5uEpsSe2AmwA/Bv2KAACKPdbFsefX1Wwgtl1MIAiIDnW5Hle8W1pntsQiAA12S9Fg9o9paPVj+dGmtoba2r2NrURAREQi+Nio/ANWjzrfq2jo0bdRgmDvfm2tLE6bStjxP03YY9EQkg9RC9/Tay+PD+9hRKzuG2mtob7RLElg132jrb3UEjD1EsQ07o6nVo/9FLQetA9o9pgNXJ+N8UvrxX+h49r0REREgrdtuYFCNyLfHvo2vY20WMjYAPcY+9oYSiSJtSjW72wxkiModZAVFbK88nbcvhRK7u98mtrxzSjEGo00avHj1W6DgVkGQW7r2mXy0e3DhrIEfbxbgFnJy4HFl+Bm+Bb/j/HxYfiPsfccZuHFv/H3HFvbG8WbL4hiL+iIh4fcfxBRYoa4JsYEvYWZsW+iCscVsKICZgJ5GH3/bxReghboYUSGZ4iYVvG/4IeD18SONwYYYbSTaI+k9pSPVj+NLbaEttoURHRBPaCtqCjUI/SvSPUBrfo2jk2b9ch+NSFRRKJupuh6KfNjQj1mjPT1EudKSM9A+vbF37rSFDprbS2ht02vQo0z2h7S31Gjj3ELNJPoJNODpK42QetA9o9pgNXJ+N8cvrxX+h49r0SEREjoVtuYFCNyLfHvo2vY20WcjYAHcY+dobyiyJtStW72wxkiModZAVFbK88nrcvhRK7u98utrxzSjEGo00qvHj1W6AgVnGQW7r2mXi0e3DCJAD555amAGsKA51+cw5nogAAIiAABZuB3fnmrdmuNfvdnnZm0AAddecea5+dPnmXO5mwAgADgHmeBJntxAeZt9wO9+9nvUq3553lvup3VGsx0Z24+eZkuZ73jBECACR27CZmYQetA9o9pgNXJ+N8UvrxX+h49r0SEREjrRtuYFCNyLfHvo2vY2wWcjYAPcY+doYyiSJtShW72wxkiModZAVFbK88nrcvhRK7u98utrxzSjEGo00avHj1W6DgVkGQW7r2mXi0e3DBGzFa29qWE9j2PPRKLYa26WtvaPcSoW6YaXYPSGI/H2u229k0bYSTkiSvzTYQNa7UttoMUP0BGhvWg9RK8SM8IfTZAzARJxjprfdvaaSPPS9JA80RDPj5K0WxzRalmrDzRI/NGREDU9o9rrHVLOcq7a8xWyto9o/r6+kiNjNusVAEVUNLbo2jY2E9cg6NRFBRErOvuvNjVQj24yvrPfo9pAVTs1OstTFEBRO5BrLb9o9jRjtQgU3oEVESjat6/b7SN6OpFOTbawUTca7ynxpYwVsCxoba2B/rXRERNoa+hlycT7AegtwX/rYrGvnG4BftBtbGdR0tCtstB7Qvse8G2sAcF3bR6dwB+igcFELrel8prYbGvtHGgvvH4mvLeEF1ssAXoxywr5yy8p2PHREjE9o55SM9jMUPxFqv9bUQABERABJ76+kYvebqWiz2vq2t8waaNnKVrWmo9pM9mSKaRQEQQE9FoxnaMwamPaz9LdZ9rvRXpN42q+et42kt41E1549p5jeVozcM0MABPJo9FlLREDE9o55SM9jMUM1Fqj9bURARERABJ7q+mIverqWiz2vq2t8waaNm6drmmo9rM9mS6aRQEQQE9Eo9XaM0KnPaz9Ldd9rvREpN42qOtN42kt41E1+49p5jedozcM0MABNlo9ElLREDM9o55rPVjMVobaUzUWt59o9ob20qtidimxAM+Udvbo2jY2U9RjqPoxFA8rKtutZjfQT06ynrPVg9pC8Rs9Ou3TFAARK6T5LYdo5zRLbQgB2oARECj+l+da7yN6XoFGPaezwB5QB5fp6mAmczZnjn7gnmQ553uXl5Xm5me8ZB3DAnefvVnnbCUCdftwnJ+gI4Z+9+ZkAdsDph2eAKdCd1Ae4A9dwsIAEA6N8mfvqfp3O4gfsBE4AC5ied5GeeKOZl+bGT8Ke8PS99g9o9paPVj+dGmtoba2r29oURAREQi+NiI/ANWjzrfq2jo0bdRgWDvfm2tLEabStjxP03YY9EQkg9RC9/Tay+PT+9hRKzuG2mtob7SLElg132jrb3UEjD1EsQ07o6mVo/9FLS9Fg9o9paPVj+dGmtoba2r29oURAREQi+Nig/ANWjzrfq2jo0bdRgWDvfm2tLEabStjxP03YY9EQkg9iC9/Tay+PT+9hRKzuG2mtob7RLElg132jrb3UEjD1EsQ07o6lVo/9FLREGU58p5g4WN3YIc4z+7OkREVEREVZ6vr/LkiK/qOSn6/oe5ciOJyvI/o68tOIZyOhjtQVcWVV4whRMIlMnKftVMmco/OhGS58k/o+Ksn7GsnwWo8p84yfIzhX0X1VV1yzlImCgWfvxbxbglXJyx8cfHxi8RYfH4iIivjIVvsYFuh+IfFnI9vYG0a/u8I10QcXo71zw/PegWZW6Bu+PIWZgWF74MUlrUfSaAYi9ccfLxReh/GIX8ZvFh9W6ApFvGfW7L2v/iEW3wFo8vK9ofraHhhyDYlTelQPaHyofK9t4NhelDg0mOb4fLbaHA2HiUOn6aCsERFA5ybjb1ByJQfclQAclQ3bmOb1DZSlATJRERcr6K9oc7Yucic2ubObPK2H69o+7JsVBr2fKHNji7MByXx6kAmcyZXkl7En+RZ5XOXh57lSsSdZI+DEn+XnXFvXGUCfcpwnK2iA45ede5sgfoD5B+cwvcCd9CujC9dQs6IMC6J8WUniXx3eggvsL44Au7icR7G+VIdx19aKZ8oeMLge6fxbxakwGcyx5Z+Xhn5V5+XoiICLnuBxcZBOxucOHsVJebLkWdftscpZ5ygolmlaeegHwH7A7mbcCe9CAeVMR0ud+QiKMS555eXh3ewbGvJ0ZeHnIH7M8B7TfHIXnWWnAG20iJADx5xZtwysKw8O57nV535ecm8WeXv3nlmbAC64A3Fs5594LkW9lbuucb8asCWwne+3AZ4LZ5uEpsSe2AmwA/Bv2KAACKPdbFsefX1Wwgtl1MIAiIDnW5Hle8W1pntsQiAA12CJAD555amAGsKw51+cw5nogAAIiAABZuB3fnmodmuNfvdnnZi0AQeeecWa5+dPjmXO5mwAgADgHmeBJntxAeZt9wO9+9nvUq3553lvup3VGsx0Z24yeZkuZ73jBHCACR27CZmYgWfvxbxbglXJyx8cfHxi8RYfH4iIivjIVvsYVuB+IfFnI9vYG0a/u8I10QcXo71zw/PegWZa6Bu+PIWZgWF74MUlrUfSaAYi9ccfLxReh/GIX8ZvFh9W6ApFvGfW7L2v/iEW3wCe595555mACc6Z555vnmq355fgEAAHluB52ZAPxmeOnudl+ZHUOdsq+eKZ5+4DomvZ+G4H4nbgHnpcCd1AAeet9zu950AKO67516fr3G4VmtB05+nnkD7gwBHTVDufnmWngC2WREGU58p6yHSN3YPuTrhTjJ848qPh44iJya44VzUFTOOuMnycnEVMPuFxsxxV6I+46IhVc8Xsj6OKaMZNwVS4l481eFERVKsNOOep8pzSxpc1Um5VVET+Y4vOPufJvqJGJKee9XSy2w9o9pwNXJ+NHbystvK0REVLLS8tq+zSK1yNaNWPG7o2vc2waYj7P68RTYLIf9vxw2YoYrVOLFTVMi98ygVocnbGELK9FJLG7S0vLM2tY40gqvGy1WuDrFkLnBnL3Fh7PI42REDM9o55rPVjMVobaUzUWt59o9ob20qtidumxAMyUdvbo2jY2U9RjqNoxFA8rKtutZjfQT06ynrPVg9pC8Rs9Ou3TFAARK6T5LYdo5zRLbQgB2oARECj+l+da7yN6foFGPaezwTTaI9o9pSMVj+NPbaE9tr0RERNPa2tqKTUI/SvSMUDrfo2vo2bdQjptSlBRGNupug66vMfQjdGjPTVEqtKSM9A+vbFHPreFDprfT2vtk2vQo1A2jrT3VGjj1ELFKPo5NPSpK42TbYU9o9pSP9j+NPba2xtrURERNPa2tqKRUo/SvSPEBrfo2ho2b9RhtNStBRGNuu+l6arMjQj1GjPf1KItKSM9A+vZFAPrSFTprfbGttk2vQp1D2hrT38Gjj/ELNKPoZNPSpK42STa49o9pSMVj+NLbK8ttr0RERNLa2tqOTUI/SvaMRDrfo2vo2bdRjKNiFFBIJOvuvK67IkQjVmjPTVKu9KSM9A+vbFELrSFDrrbS2vt02tQo102vrT0UGjjFELFOPr5NOTpI42TbYU9o9pSP9j+NPba2xtrURERNPa2tqKRUo/SvSP0Brfo2ho2b9RhtNStBRGNuu+l6arMgQj1GjPf1KItKSM9A+vZFAPrSFTprfbGttk2vQp1D2hrT38Gjj/ELNKPoZNPSpK42i5ADx5xakAGcIw55eUA7noiACIiAABbuB3X1lYdleOXnfFvZG0CTedeMeZ8+dHlnlG5uwLgwLgH+eB7ntxAS5t9Qud+fntYq55Z3FvOZLXGsL0aV4ef1gnpbxjzHwACx2rC5KUiID5+U16X/mTOoU3l4+oheU+U+U354VOReRZ6A85gCfkU5Tk6Y+QQlOU6Cm+XNeReFTugr4k9TXPgQ+WB+is+NR5vKICiN1D2Hk+U+Tinngjw6G4iIhT9c+Dl7xO1PW6JvpRzogWyfxbxakwGcyp4ZaXhltR5eXruIi7vsByYbBvxucMHsVJfbK0WdfYgUdY5OgrF0lbcegH5pzBrvLcSe8CFc1MR0uRyQi6MS55ZSXx1egbGP50ZcHnI26MsB7TfHEX1eWnAW20i7IHSXxbkFnYy7Hnl/Bn+RbzXOXh5fmxsecYZ+DFn+HnHFvXG8WffowjJ+iAQ4ecexMhfob5BucAvcSV8GugCscRs6IOqwJ9GHnyXxdeggfoLKaAu7hcV/G+UIex18aK68YWcLS99g9o9paPVj+dGmtoba2r29oURAREQi+NiY/ANWjzjfq2jo0bdRgWDvfm2tLEabStjxP07YY9EQkg9RC9/Tay+PT+9hRKzuG2mtob7SLElg132jrb3UEjD1EsQ07o6mVo/9FLgWyfyXxakwGcy5wZeXht5R5eXriIiLvsBxcbBuxucfEsVJeTLkWeccuEoY7SgjB0laeegH5LzB7uLYSe8CFelMR0udeQi6MS55ZSXh1ew7GP54ZeDnIG7MsB7TfHIX1eWnAW2whoIpT1x7XwxLIrspQzWTU/U9Mcc+U+XTRTkRc4wiylPE401w6Q+XG1MUc7UeYocTlE1iu1iqJnFPhE+Zg+Wi+qDtdKIiqs5X5PsdceTWjjYNnqqqqIjH9R+X871TBHHI6qiLt0STaI+k9pSPVj+NLbaEtsoURHRBLaCtqOjUI/SvSPUBrTo2jk2b9ch+NSFRRHJ+puh6KfJjQj9mjPT1EudKSM9A+vbF37rSFDprbS2ht02vQo1D2h7S31Gjj3ELNNPoJNODpK42hBWzxbxbggXJwxH7x8XvH4iIhvH28RaxsW618BaBW/FkbNvbG0W/OGPi1tSE7EYcvGhBbs4oVoIFoX4iFx+yWsVloKIHH995LH3x9vHIGhbLX8ZvFh8W6IoFvImxnb31h8b4IWSxSzxo9pwsXJ+BH7y8fvL0iIRLHy8da9jWK1+NalWPG7I0vc2wWYLHP61pbELEbcv1x1YIYoVOLVZXIi1wysVodnbKIHG9FJLH7y8vPM2tYI1kYvGy0WuLrVmLnBnb3Fh/DIIWB5QB5fp6mAmczZnjn7gnmQ553uXl5Xm5me+ZB3DAnefvRnnbCUCdftwnJ+gI4Z+9+ZkAdsDph2eAJdCd1Ae4A9dwsIAEA6N8mfvqfp3O4gfsBE4AC5ied5GeeKOZl+bGT8Ke8PC+915555mMNj6Z221rbbWr29rUAkAEVi9NmZPANSi1vv";


encodedP+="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";


encodedP+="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";


encodedP+="rQfSSIYi9cdvbxReg3GoX8ZvFh9W6ApFvCfW7L2P3iEW3ATbYU9o9pSP9j+NPba2xtrURERNPaWtqKRUo/SvSP0Brfo2ho2b9RhtNSvDRGNuu+l6arMhQj1GjPf1KItKSM9A+vZEAPrSFTprfbGttk2vQp1D2hrT38Gjj/ELNKPoZNPSpK42A5QB6fp6mAlczZnjnngnmY555qvo55ma2e95B3BAnefvlnnXCUCdfuQ1p2wA4Z+9+ZkABszpj2eQGdAd1Ae0A+dw8AAEA5Ncmedp9p3O0odsBC4AAZGeN6OedqPZnebabQOe8PRIBXystpws/J/BNbIvW6si8vLbPW/W+xzxjYPbus1j2vo8tsWzW8xcr7MabWQXaxWPviVctWJurFcgVZAVysVoxr5KABRLZBrG7bLaySttQFhQVUSIizX82+bbTy82ugZVAxYiTcabynxpcwVsCxoYa2hvrXRERN4a+hqysX7AegdwX/KYrGvnGYZTsBxdFdQ4pChuvJ6Q7cfsG2swcV3zB6dzB7ioYFELre18poYaGvtHGgfLH8mvKeEF2MsBX4xxwr5xy8p6PGQetA9o9pgNXJ+N8UvrxX+h49r0REREirdtuYFCNyLfHvo2vY20WMjYAPcY+9oYSiSJtSjW72wxkiModZAVFbK88nbcvBRK7u98mtrxzSjEGo00avHj1W6DgVkGQW7r2mXy0e3Djvm7xbxakwmc6xUn15S/XriICOUl9RaxsXXAuYewG+XsVFvbm0AReSevBsi8dBeNeCpkfrt8B6cAsC5ju5uwC9RwM6IDXtV8XXknJfeLKgfvJ0ZfXnIC6MsBrYyxwX2xx+a5PKjWKQ+U9ajPmTKJLZSUttJdZeUoizuIgj9NTY9CNqTy1nU5Tc6HWCQoPHjrIeMIlnl6eRv0JYo9kC6T+RB81SJzdXndeQi/zeJJZS0tFSNI204LZT1h7oKzT5IMQ06U16Wk/WGHhIL9T0lLUk9L0vP5QnSQkzU9PZH+UOWSRTVZP4mi/lPk40lk+T+XS1ISP7ZIYpITlF1iP0j+IkJPUI+Zg+Si/ofpZKLyKB5LJPZ9NSTSjvYNji++aIiL9Q+UJ7xQFUGo/5C/smRoIEfrxrgFnJycH1m+Bn+Bb9r/Hx8fiNsfscZ+GFv+H7HGvbG8WbL4hqJuiEjwfcf5hRYoaYBuYEfYdZsW+gBscVsKIBRAJ5GH79rxjeghboYUqEZIivVvG/44eP58aGNAYaYbSTaI+k9pTPVj+NLbaEtsoURHRBLaCtqOjUI/SvSPUBrbo2jk2L9ch+NSFRRHJ+puh5KfITQj1mjPT1EudKSM9AuvbF37oSFDprbS2ht02vQo1Dmh7S31Gjj3ELNNPoJNODpK42gWfvxbxbglXJyx8cfHxi8RYfD4iIivjIVvcYVuh+IfFnI9vQG0a/u8J10QcXp71zw/PegWZSyBu+PIWZgWF74MUlrUfSaAYi9ccfLxReh/GIX8ZvFh9W6ApFvGfWzL2v/iEW3wRoIEfrxrgFnJycH1m+Bn+Bb9r/Hx8fiNsfscZ+GFv+H7HGvbG8WbL4hqJuiEjwfcf5hRYoaYBuYEfYdZsW+gBscVsKIBRAJ5GH79rxjeghboYUqEZIivVvG/44eP58aGNAYaYbi4AHx5xZ94ysIwAb54m5429efe8W+W+1nVkb8Y64AvFsZ59oG0W9tfuecRcagCawne+3QfgoJ6vEpsWe0GuwA7xvaKAAiINdbHsecWxWwgdF1MAAiIDvX5H2eYW5JltsQSLAt2RIDXx49pys/h6BPbKvW68i8vLaPW+W+BTRjbPausxD2vo0ts27W8hXrSdZPGQXaxnPtqNchUJuvHcgVZAVSs1IxrZKABRLJRrHvfLaySttQFxAFUSIijV82Or7T6I2tgdSAxt2REGU58p5g5WN3YIc4z+7OkREVEREVZ6vr/LmiK/qOSn6/oe4ciWJyvI/o68t+IZyOhgtQVcWVV4wlSMIlMjKfsUPmco/OhCy58k/o+JsnLGskwWo8p84yfIzhX0X1VU5yzlImCREGU58p6yHSN3Y/uTrhTjJ848qPh44iJya44VzUFTOOuMnycnEVMPuFxsxxV6I646IhVc8Xsj6OKaMZNwVS4l481eFERVKsNOOep8pzSxpc1Um5VVET+Y4vOPufJvqJGJKeexXBFAB9r56qHFTwZrvnUgnmp55o9rr51mdme+6x0AnnefflnnYmU8dQqNox2IA7a9++ZjQQAAZjmePXc9dFMeIAOezDAAABK5PmfZ9p53SIoRgA24ARICe91Oea6+d3eYmKcSewDREDM9o55rPVjMVobaUzUWt59o9ob20qtidumxAMyUdvbo2jY2U9RjqNoBFA8rKtutZjfRT066nrPVg9pC8Rs9Ou3TFAARK6T5LYdo5zRLbQgB2oARECj+1+da7yN6foFGPaezwTcabynxpcwVsCxIYa2hvrXRERN4a+hqysX7AegdwX/KYrGvnGYZTsBxdFdQ4pCpuvJ6Q7cfsG2swcV3zB6dzB7ioYFELre18poYaGvtHGgfLH8mvKeEF2MsBX4xxwr5xy8p6PGDnMZ5555mICs6ZfObZ91vgAAAOfXW56bmXbvmrcIAFvu9n15jWMNlqZkgwSSeu6r1vXsQ2RCD6uPABZIsZmIAN98OAANvnVfNvuXl9upnoRtx0z1vnkALiyAFeCZC9eRLeaat3A5QB6fp6mAlczZnjnngnmY555qvo55ma2e95B3BAnefvlnnXCUCdfuQ1p2wA4Z+9+ZkABszpj2eQGdAd1Ae0A+dw8QQEA5Nciedp9p3O0oNsBC4AAZGeN6OedqPZnebabQOe8PTTaU9o9pSP9j+NPbK09trURERNPa2tqKRUI/SvSP1Brfo2ho2b9QhtNStBRKNuu+l6afMQQj1GjPT1KqtKSM9A+vZFAPrSFTorfT2ttk2vQp1D2hrT38Gjj/ELNKPoZNPSpK42jWKQ+U9ajPmTKJPbeUttJdZeUriDiIgz9NTY9CNqTy1nU5Tc6HWCQoDFjbIWMItsjyeSvUJUo9ki6T+SB81SJzdXnVeSi/zeNJbS0vFiNI2k4LZT1hroJ/f6IEQ06U16ak/WGHi4AHx5xakAGcKw51eEC7noiACIiICBZuR3X1lYdmveXnfFvZG0CTedeMeZ4SdHhnlC5igEggLgW+cB7ntxAe5N9Qq9e/ntYi2wZ3FvOZL3GsL0aW8ee5gnZ7xjxHwACx27G5GQAZQB59p6mDlcwZvvnXgHmY555uvr51mY2e+5B0BDHefvtnnZiUMdftAkp0AA7a+9+ZnABizpj2ecFd8d1AW4AO9wMQQEAKtcucdp9p3GIoNgBy4AAZGeN5Oeeq+ZveYGbCKewDhIL9S0lJhP9L0v8oJM/kiUiL/MiL//4p9mIfSnJSa1JfJPS9Qu/8JFFU5KU9YNSSSOkin8Qr+T9kJ/kjYTn9kMkkokJlSWEWdYEiflNE2Qeo9T5JY+ZITSQk/uM+u/xPlktIVDQetg9o9pgNXJ+N8UvrxX+h49r0REREjrdtuYFCNyLfHvo2vY20WMjYAPcY+9oYyiSJtShW72wxkiModZAVFbK88nbcvhRK7u98itrxzSjEGo00avHj1W6DgFkGQW7r2mXi0e3DREGU58p6+HWN3Y8mTohTjJ848qMh44iJya44VwUlzOOuMnycnAVMPuJ9sxxV6I646IhVc8bsjzOKaMZ9wVSwl483yFERVKvNmOcp8pzSxpc0Um5VVETOb4vOPufJvKJFLKeexfIxujFh4UG6Aeh6hxcZowXDHuozMuI4fepzXqBScFeoXGfWPQF7qPcZQ6eBxcNqFGFbxd6jNOjOHNdoz2MG6sxZ5atZYoXJRJhxRHhfYRj3gfg2eF6Yc1OHBXoL7j7485wXoxgWjjm7xbxZgAWt6xHf54d/noiABOPW+RaxnXb1+peAE/HvY1vYG0WRvOfiBReEdG+xvG5ndvQgF6uFgF4jt5uwA8d3eKAPntVdbHvT1vOoGhcs1EZvHj0WKAjFnI25zr2xheK4M2QTaI+k9paP9j+NrbaGtsoUR3dBvaCtqOTUI/SvhP0Brfo2hk2b9QhqthnTRGBuh+gJabghQT2GjPT1EMdKRM9C+vRF38oSGDprbY2htk2fQg1L2grb3dGjT/ULNKPoJNORpGw0RIFU58p5g5UN7U5U4y++OkRFVUREVR7urzrlCKMKOTn646+5XiOIztIvo64pOIZyOzjtQVc+2U0zpWM7lMjOftU/uc4vOhDyJ43zK+KsmLGsk0Uo45M4ifIjhX0X1VU1yjkImAB5QB5fp6mAmczZnjn7gnmQ553uXl5Xm5me+ZB3DAnefvVnnbCUCdftwnJ+gI4Z+9+ZkAdsDph2eALdCd1Ae4A9dwsIAEA6N8mfvqTp3O4gfsBE4AC5ied5GeeKOZl+bGT8Ke8PhoIpT1x7XwxL4rspQzWTUzU9Mcc+U+XTRTkRc4wiylPk401w6A+XG1IUc7UeYocTlF1iu1jqJnFPhE+Zg+Wi+oDtdKIiqs5X5PsdceTWjjYNnqqqqIjH9R+XM71TBHHI6qC7t0C7QB6Xl6WDmc7pXjnrA3mQZ53KUl57mSecdZJ3DAnufnXnnnCYCefpwXJ20475eBepmgPszrJ6dArdCd9Au0A9dJ86AMA5N8WenqXJ3O0gfgMI0AO7ieB6OeVINaleYKTAOeMPCe595555mACc6Z555vnmq355fgEAAHluB52ZAPxmeOnudl+ZDUOdsq+eKZ5+4jomvZ+G4H4nbgHnpcAd1AAeet9zu950AKO67516fj3G4VmtB05+nnkD7gwBHTVDufnmWngC2WiJADx5xZtwysKw8O57nV535ecm8WeX/3nlmbMK64A3Fs5594LkW9lbuucb8asCWwne+3AZwIZ5uEpsSe2AmwA/Bv2KAACKPdbFsefU1Wwgtl1MIAiIDnW5Hle8W1pntsQiAAF2gW/vxbxbsgXJyxwYfHxh8RcfH4iIiuvIRhsTluh+YfFkY9vYG0W/vvo98QcXgr1jwPfehWhW6BnuPMWZsWFf5MRlrVfSioYi94cfHxBeh/GLX8ZvFt9W6IpBvGfGAL1s/iEW3wREzU+ktqys/h/FPXKvSKMqytLbPZDqyBTeTYPaus1T2vk0ts27aCxkrBPWDKQHK+QNtqNcfUEujLcjdBDVSs1A9bJF3RRL4Br6bdLaCSPtQ5BQV1RHejYM6yr7T60ytTdRM9YiS9Ng9o9paPVj+dGmtoba2r29oURAREQi+NiY/ANWjzrfq2jo0bdRgWDvfm2tLEabStjxP0/YY9EQkg9RC9/Tay+PT+9hRKzuG2mtob4SLElg132jrb3UEjD1EsQ07o6mVo/9FLCe595555mACc6Z555vnmp356fgEAAHluB52ZAPxmeOnudl+ZDUOdsq+eKZ5+wjomvZ+G4H4nbgHnpcAd1AAeet9zu950AGO67516fn3G4VmtB05+nnkD7gwBHTVDufnmWngC2WSyWw9o9pwNXJ+NHbysfvK0SERLLS8ta+zWK1+NaNWPG7o2vc2wWJj3Ny1RTILPb9v2x2YoYoVOLFRXMi18ygVocnbGELK+FJLG7S8vLA2tY40gqvGy0WODjFkLnBnr3Fi7PII2gWyfyXxakwGcy5wZeXht5R5eXriIiLvsBxcrBuxucfHsVJeTLkWecceEoY4eggh0laeegHxLzB7uLYSe8CFelMR0udeQi6MS55ZSXh1cw7Gv54ZeDnIF7MsB7TfHIX1cWnAW2wC7QB6Xl6WDmc7pXjnrA3mQZ53KUl57mSecdZJ3DAnufnXnnnCYCefpwXJ20475eBepkgPszpJ6dArdCd9Au0A9dJ86AMA5N8WenqX53OEgfgMI0AO7ieB6OeVINaleYKTAOeMPCJAD555Zl4ys6AMOZ7nV535+fucWeXn3nRmbMS64AHnu5594DkWdlYuecDeegCazne+3AZIEJ6uPpsedGAm4AMBPeIAACK9dbnueeX1WAgRt1AAAiIDnW53le/W5pnpAQSYwN2jWKQ+U9ajPmTONLZSUtlJdZeU7i7uIgj9OTY9CNiTz1nU5Tc6HWCSoDDjbIePrtkl+SSv0N0s9kC6T+RB81SJzVVndeSiPzeJJZeUvFSMI2k4LZT1h7oK/T5IMQ02U17Wk/WGHDncZ5555mICs6ZfObZ91vgAAAOeXW57bmXbvmrcIAFvu9n15jWMNlqZkQwSSeu6r1vXsQ1RCD6uPABZIsZmIAN98OAANvnVf9vuXl9upnIRtx0z1vnkALiyAFeCZC9exLeaat3REEU58p6+nROHU8qTgpTjJ8p8p8p04yJyaY40wknyOOcsnycnEZcOvJ8sh5l+I6w6IhVQUXUHyPKSMp9wVRwp783SFEBRLvunKcp8pyRyRcxVm5FRETOb6vOPufJvKdFLaOOicTTa49o9pSMVj+NPba09tr0RERNPa2tqKTUI/SvSMUDrfo2vo2bdQjtNSlBRGNupuvK6rMfQjVGjPTVEqtKSM9A+vbFEPreFDprfT2vtk2sQo1A2vrT0VGjjFELFKPr5NPSpK42A5QB6fp6mAlczZnjnngnmY555qvo55ma2e95B3BAnefvlnnXCUCdfuQ1p2wA4Z+9+ZkABszpj2eQGdAd1Ae0A+dw8AQEA5Ncmedp9p3O0oNsBC4AAZGeN6OedqPZnebabQOe8PREj+9o9JSP9jMlP2BKh8oURHRERjdO0i+II/RriWjz2vqGhv0bSNj6NomnI9pvdHrKaRb0QT/9EZ/ZWM8G0jaz9IZeNrrRIpOG2qHht41kx41H0OE9pGjZlo/cM0NPxOFo9GlLBFAB9r56qHFTwZrvnUgnmp55o9rp51mdme+6x0AnnefflnnYmU8dQqNox2IA7a9++ZjQQAAZjmePXc9dFMeIAOezDAAABK5/mfZ9p53SIoQgA24ARICe91Oea6+d3eYmKcSewDje6Q+U+WhPqT9OJZeUnl5V5OXoiIiIkT9ORY/CNhTyXvV5TU4n+CSpDPfZ5eHotnleTyv471k+IiYQ+RB+/Tl09PndeSiHzeJ5ZeUl3iPI2E6L5TXn7oITD6IcQ43U1baU/+KHQTaI+k9paP9j+NrbaGtsoUR3dBvaCtqOTUI/SvhP0Brfo2hk2b9QhqthnTRGBuh+gJabghQT2GjPT1EMdKRM9A+vRF38oSGDprba2htk2fQg1L2grb3dGjT/ULNKPoJNORpGw0R0MH62xpYwVsEwGatLB3bERERERERBnsh/rKKgtKchr4vKflK7BXlvt8sq8h+La7aJytwXcUXcp8sCXYeCwV2CygcetvKSkSJ8m/KfJmH7GsH4kp8pv6AbSnBT3HzRNy1jF2FgCe595555mACc6Z555vnmq355fgEAAHluB52ZAP5meOnudl+ZHUOdsK+eKZ5+4DomvZ+G4H4nbgHnpcCd1Ageet9zu950AKO67516fr3G4VmtB05+nnkD7gwAHTVDufnmWngA2WCUfvbb5b6EHh47Oefn55+Zefn8AgAM/iVLuaFAJ+ifl3q+vQU6U3g/Cl+eaXIA1P6vfTJEdUwlM4vgUROUlz6wWVzWfgAKRq9eefn5ZeJ/mkTeSvp58UMhBBMkcU7j1u/omUP6QWvM9rxpwAXJy98cvrxy8R8vr0SERGzoVtsYFih+LfGvo2vQG0WNPsgPcY8dQbRj6PvisWt2IBmiPMWZgWFb44d3fcvhRIbi98uvLxxehHG40kavHh1W6AgVvGfW7r2PXiEWnACUfvbb5b6EXh47Oefn55+Zefn8AgAM/iVLuaFAJ+ifl3q+vQU6U3g/Cl+eaXIA1P6vfTJEdUwlM4vgUROUlz6wWFzWfgAKRq9eefn5ZeJ/mkXOSvp58UMhBBMkcU7j1u/omUP6QTaI+k9pSP9j+NrbaGtsoUR3dBvaCtqOTUI/SvhP0Brfo2hk2b9QhqthnTRGBuh+gJabghQT2GjPT1EMdKRM9A+vZF38oSGDprba2htk2fQo1D2grb3dGjT/ULNKPoJNORpGw0TIJXxstLjFXJ8lccLERsy0iFVEiIVNYrVuI1ytLyrfL7LGjb0mVYLPP9bK8V4HxzyFsihQQlWxG8HVsh5xlbsMssocrvy+M+98ci2vLM202oX0bK8WLIxS8s1mEWmVTFvs3I/DRIzH609prPVj2B1mtM9Eo0QzREQDBNpj9Eo32vR2j9rbo2jV2ExQhttPTaMtR/abSNNiPUQDGjaSj9Erd6MREuusCuttqune22kz2jtk2Y2g17KaPdTazUa49sE0MNBNGo1K2LjWKQ+U9ajPmTONLZSUtlJdZeUri7uIgj9OTY9CNiTz1nU5Tc6HWCSoDDjbIePrtkluSSv0N0s9kC6T+RB81SJzVVndeSiPzeJJZeUvFSPI2k4LRT1h7oK/T5IMQ02U17Wk/WGHREGU58p6+nROHU8qTgpTjJ8p8p8p04yKya440wknyOOcsnycnEZcOvJ8sh5l+I6w6IhVQUXUH2PKSMp9wVRwp783SFEBRLvOnKcp8pyRyZcxVm4FRETOb5vOPufJvKdFLaOOicREGU58p6+nROHU8qTgpTjJ8p8p8p04yKyaY40wknyOOcsnycnEZcOvJ8sh5l+I6w6IhVQUXUHyPKSMp9wVRwp783SFEBRLvOnKcp8pyRyZcxVm5FRETOb4vOPufJvKdFLaOOici7IB+Xx5twCcypwp7leef7iICLuIAB7uBn7A+YZ+ePFsZ5eQLmeOsC7Xpa7CXDC+exlugAfoABLnBmVwCYnQl8F3mV5XXu3W955V8eeHGbGn18Lx7CV5cmfnAizHiANxmnC5G0iID4+U9aX/mTMoUvlI+oheUOU+Ul5YVOTeRZ6w89giXkU5Tk6L+cTlOW6Cg7XNS9QNTvgr4oNTVPgQ+WB+ik+BRZjKLCiN1D2PkuU+Tivvgj47";


encodedP+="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";

const pdb=unpackP(encodedP);
fs.writeFileSync("P402-deletions.json",JSON.stringify(pdb));

const H439=readRows("ejhfkiejhfdibdfhjecfiehdbdfacecfieadbdfhcecfieadfekjihhijkefYedcihabcdefflkjihhijkeffekcihhijdefflkcihhijdefflkjihhijdefcfiehkfekjihcfbehdflkjihcfiehdfekjihcfiehdflkjihcfbehdYedcbajmilokflkjihcfbehdfedcbacfiehdYedcbacfiehdfedcbacfiehdfekcihcfbehdfedcbhZgggggdheifcggggggdhlifcggggggkhlifcZgggggdhebfcZgggggdheifjgZggggkhlifjggggngkhlimjggggggdhlifjggggggkhlifjggggggkolifjggngggkhlifjggggngdaebfcggggggdaebYcnnnnnnkhlifjggggggdhebYcdheifjikmojldhlifjikmojldheifjbdfhcedhlifjbdfhcekhlimjidmhjekhlimjikmhjekhlifjidmhcedhebfcikmhjedhlifjikmhjldhebfjbdfacedhebfcbdfacXkolimjikmhjedaeifcbdfhcedheifcbdfhcedheifcbkfhcedheifcikfhcekhlimjidmhjldaebfcbdfacekhlimjikmhjldaebfcidfacedhebfcbdfacekolimjikmhjlabcdefZgggggabcdefgggggghijklmnnnnnnabcdeYgggggZabjdefgggggghijkefggnngghijdlmggggggabcdefZZZZZZhijklmgggggghijklfgggggZhijkemggggZgaicdefZgggggaicdefggggggaicdefgnggggaijdefgggggghpjklmgggggghbjdefggnggghijdefggnggghijdefgnngggabcdeYgggggghicdlfgggggghicklfggggggabcdefZZZZZghijklmgggggnhijdlfggggggabcdeYZZZZZZhijklfgggggghijkefggggZghijdlfgggZggechfdiechfdbejhfdiejhfdbejhfkiejhmkiXcafdbXcafdbejhmkiejhmkiejhmdiejhmdiechfdbljomkiechfkiechfkiechfkbechfkbecafdbechfdbljhmkiljomkiechfdiechfdiljomkpljomkpechfdiejhfdiechfdbechfdbljomkiljomkiechfdbejhfdbejhfkiechfkiXcaYdbXcaYdbejhfkiejhfkiejhfkbejhfkbejhfkiljhfkiejhfdiechfdiejhfdiejhfdiejhfdbejhfdbejhfdiljhfdiechYdbechYdbljofkiljofkiechfdbechfdiljhfkiljhfdibdfacecfiehdbdfhcecfiehdikmhjlcfiehdidfhjljfilhkidfhjejfilhdbdfhcejfilhkbdfhjecfbehdbdYacecfbeadikfhjljmilhkbdfacecfbeadikmhjljmilhkbdfhcecYbeadikmojljfilhkbdfhcecfbeadikmojljmilhkidfhjljfiehkidfhjejfiehdbdfacecfiehkbdfacejfiehkikfhjljfiehkikfhjljmiehkikfhjejfiehdikmhjlcfiehkikmhjecfiehdikmhjljfiehkikmhjljmiehkikmhjejfiehdidfhjejfilhkikfhjejmilhkfedjihhijklffekjihhijklffedjbhhijkeffekjbhhijkefYedcbhabcdefflkjiohijklmflkjihhijklfflkjbhhijkeffekcihhijdlffedcbhhijdeffekcbhhijdeffldjihhickeffedcihhijklmfedjihhijklmfedciahijklffedjiahijklfYXdcbaabcdeffekjihhijklmfekjiahijklffedjbhhijkemfedcbahijkeffedjbahijkeffedcihabcdefmlkjpohijklmfedjihabcdefmlkqpohijklmfedciaabcdeYmlkjphhijklffedcihhbcdeffedcihhicdeffedjihhbcdeffekjihabcdefmlkjihhijkefYedcbaabcdefflkjihhijklmYedcbaaicdeffldcihhicdeffldjihhicdefmekjihhbjdeffedcbahijdefmlkcihhijdefmlkjihhijdefjfiehkfekjihjfilhkfekjihjfiehkmekjihjfiehkmlkjihjfilhkmekjihjfilhkmlkjihjfiehkfedcbacfbeadflkjihcfbeadmlkjihcfieadflkjihcfbehdfedciacfiehkfedcihcfiehdfedciajmilhkfekjihcfbeadYedcbajmilhkflkjihjmiehkmlkjihcfbeadfedcbajmilhkmlkjihcfieadfedcbajfiehkfekcihggggggggggggjfilhkfedjbhcfbehdfedjihcfbehdfldjihcfiehdfedjihcfbeadfedjbhjmilokfedjihjmilhkfedjbhjfiehdfekjihjfiehdflkjihjfilhdfekjihjfiehkmlkjiocYbeadfedcbhjfilhkmlkjiojfiehdmekjihjfiehdmlkjihjfilhdmlkjihjfbehdfedcbajfiehkfedcbhjfilhkfedcbhjfiehdfedcbacfbehdfedcihcfiehdfedcihcfbeadfedcbhjmilhkmlkjiojmiehkfedcbhjmilhkfedcbhjfiehdfekcihggggggkhlpmjggggggkolpmjgggggndheifjggggggdaeifcggggggdheifcgggnggdheifcgggggnkheifjggggggkheifcgnggggdheifcgZggggkhlimjgZggggdaebfcggggggdhlimjZZZZZZdaebfcggggggkhlimjZZZZZZdhebfcggggggkolimjggngggkhlimjggggZgkhlifjgggZggdaebfcgggZggdhebfcggggggdaebfcnnnnnnkhlimjggggggdhebfcggggggkhebfcgnggggdhebfcggZgggdheifjggZgggkheifjggggggdaeifjggggggdheifjgggnggdheifjgggggZdheifcggggggkheifjgggnggkheifjggggggdaXbYcngggggkhlifjggggggdaebfjggggggdhebfjgggggZdaebfcgggggZdhebfcggggggkhebfjdheifjikfojldheifjbdYhcedaebfcbdfhjedaeifcbdfhjedaebfcidfhjedaeifcidfhjekhlifjikmojldaebYcidfhcekhlifjpkmojlkheimjidfhjedaebfcbWYacXkhlimjidfhjekheifjidfhcekheifjikfhcekhlifjidfhcedheifcbdfhjedheifcbkfhjedhebfjikfhjldheifjikfhjldhebfcikfhjedheifcikfhjedhebfjbdYacedheifjbdYacedhebfcbdYacXkolimjikfhjedaebfcbdfajekhlimjikmhqldaebfcidfajedaebYcbdfacekhlifjikmhjldaebYcidfacekhlifjpkmhjlkhlifjidfacekheimjidfhjlkheimjikfhjlkhlimjidfhjlkheifjidfhclkheifjikfhclkheifcidfhcekheifcikfhcedhebfcbdYaceabcdXfgggggghijdemgggggghijkemgggggghijklfgggnnghickefgggngghijkefgggngghbcdefgZgggghbcdefggggggoijklmnnnnnnhbckefgggggghbcdefnggggghbjdefgZgggghbjdefgggggghbjkefggggggoijklmgggggghbcdefgZZZZZoijklmngggggabcdXYgggggghijklmggggnnhijdlfggggnghijklfggggnghicdefgggggghicdefgngggghickefgggggghicdefnngggghijkemgggggnhijdefgggggghijkefggggggopjklmgggggghijdefgggZgghbcdeYggggggoijklfggggggechfdiechfkiejhfdiejhfkiecafdbljhmkiljhmkiejhmkiecafdiecafdiljhmkpljhmkpljhfkiljhmkiecafdbecafdbljhmkiljhmkiechfdiecafdiechfdbecafdbljhmdiljhmdiljhmkiecafdbejafdiejafdiejafdbejafdblchfkilchfkilchfdilchfdiljhfkiejhfkiecaYdbecaYdbljhfkiljhfkiecafdbecaYdbljhmkiljhfkiljhfdiljhfdiljhfkiecaYdbecafdbecafdiidfhcejfilhdbdYacecfbehdikfhjljmilokikfhjlcfbehdidfacejfiehdidfhcejfiehdidfhcejfilhkidfhjecfbehdidfhjejfbehdidfhcecYbeadidfhcecfbeadikfhjejmilokikfhcejmilhkikfhjecfbehdikfhjejfbehdikfhcecfbeadidfacejfiehkfXdcbhhbcdeffedcbhabcdefmlkjiohijklmmlkjihhijklffedcbhhbcdefmlkjiooijklmfedcbhhicdeffXdcbahbcdefmedjihhbcdefmekjihhbcdeffeWcbahicdeffedcbahbcdeffedcbahicdefmldjihhicdefmlkjihhicdefcYbeadfedjihjfilhkfedjihcfbeadfedjihcfbeadfldjihjmilhkfedjihjmilhkfldjihjfiehkfedcihjfilhkfedcihjfiehdfedciajfbehdfedcihjfiehdfedcihggggggdheimjggggggkheimjggggZgkheifjggggggdaXbfcngggggkheifjkheifjidfhjlkheifjikfhjlkheifcikfhjekheifjpkfhjlhicdefggZggghickefggZgggZZZZZZdaebYcdaeifcidfhceggngggdhlifjggZgggdheifcechfdiljomkpejhfkiejhfkbkaeifcidfhcejfiehdfedcbhgggZggdhebfjZZZZZZdheifc",12);

function stats(g){
 const n=g.pts.length,adj=list(n,()=>[]),d=list(n,()=>[0,0]);
 for(let [t,es] of [g.edgesH,g.edgesP].entries())for(let [i,j] of es){
  adj[i].push([j,t]);adj[j].push([i,t]);d[i][t]++;d[j][t]++
 }
 let mixed=d.map(([x,y])=>+(x&&y?1:0)),k=mixed.reduce((a,b)=>a+b,0);
 let vertex={},edge={},junctions=[];
 for(let i=0;i<n;i++){
  let r=k-mixed[i];
  for(let [j,t] of adj[i]){
   if(mixed[j]&&d[j][t]===1)r--;
   if(i<j){
    let u=k-(mixed[i]&&d[i][t]===1?1:0)-(mixed[j]&&d[j][t]===1?1:0);
    edge[u]=(edge[u]||0)+1
   }
  }
  vertex[r]=(vertex[r]||0)+1;
  if(mixed[i])junctions.push([i,...d[i],r])
 }
 return {k,vertex,edge,junctions}
}
function runSeries(old){
 const H=old?H449:H439,o=old?228:209,order=old?[401,9,170,181,187,410,173]:[125,141,133,117,381,388,130];
 const HA=geom21(H,7),PA=mgraph(P);
 check(edges(HA).length===(old?2198:2103)&&idx(H,zero())===o);
 validateP(pdb,PA);
const colorsP=P.map(([a,b,c,d])=>((a+b+3*c+d)/4)&3);
 check(valid(PA,colorsP,4)&&colorsP[109]===0&&colorsP[218]===0);
 const orig=H.map(p=>paint(p,1012,3387));
 check(String(order.map(i=>orig[i]))==="1,0,2,0,2,2,3");
 let defect=new Map();
 if(old){
const perm=H.map(p=>idx(H,mul(p,root(1,0))));
check(!perm.includes(-1)&&new Set(perm).size===449);
for(let i=0;i<7;i++){
 let c=[];orig.forEach((x,j)=>c[perm[j]]=x);c[o]=1;
 let bad=edges(HA).filter(([x,y])=>c[x]===c[y]);check(bad.length===1&&bad[0].includes(o));
 defect.set(bad[0].find(v=>v!==o),c);c.forEach((x,j)=>orig[j]=x)
}
check(order.every(i=>defect.has(i)));
}else{
for(const [i,s,t] of [[125,759,3580],[141,766,3403],[133,506,3773],[117,766,3403],[381,505,3710],[388,765,3467],[130,759,3580]]){
 let c=H.map(p=>paint(p,s,t));c[o]=c[i];
 let bad=edges(HA).filter(([x,y])=>c[x]===c[y]);check(bad.length===1&&bad[0].includes(o)&&bad[0].includes(i));
 defect.set(i,c);
}
}



const records={"4048":{"e":20391,"centers":[438,439],"tips":[657,1058,1459,1860,2261,2662,3063],"groups":[0,0,0,0,1,1,1],"rods":[["l0",0,440,125,657],["l1",0,841,141,1058],["l2",0,1242,133,1459],["l3",0,1643,117,1860],["l4",1,2044,380,2261],["l5",1,2445,387,2662],["l6",1,2846,130,3063],["a0",1,3247,438,3464],["b0",0,3648,439,3464]]},"4058":{"e":20486,"centers":[448,449],"tips":[667,1068,1469,1870,2271,2672,3073],"groups":[0,0,0,0,1,1,1],"rods":[["l0",0,450,400,667],["l1",0,851,9,1068],["l2",0,1252,170,1469],["l3",0,1653,181,1870],["l4",1,2054,187,2271],["l5",1,2455,409,2672],["l6",1,2856,173,3073],["a0",1,3257,448,3474],["b0",0,3658,449,3474]]},"4850":{"e":24455,"centers":[438,439,440],"tips":[658,1059,1460,1861,2262,2663,3064],"groups":[0,0,0,1,1,2,2],"rods":[["l0",0,441,125,658],["l1",0,842,141,1059],["l2",0,1243,133,1460],["l3",1,1644,117,1861],["l4",1,2045,380,2262],["l5",2,2446,387,2663],["l6",2,2847,130,3064],["a0",1,3248,438,3465],["b0",0,3649,439,3465],["a1",2,4049,439,4266],["b1",1,4450,440,4266]]},"4860":{"e":24550,"centers":[448,449,450],"tips":[668,1069,1470,1871,2272,2673,3074],"groups":[0,0,0,1,1,2,2],"rods":[["l0",0,451,400,668],["l1",0,852,9,1069],["l2",0,1253,170,1470],["l3",1,1654,181,1871],["l4",1,2055,187,2272],["l5",2,2456,409,2673],["l6",2,2857,173,3074],["a0",1,3258,448,3475],["b0",0,3659,449,3475],["a1",2,4059,449,4276],["b1",1,4460,450,4276]]},"5652":{"e":28519,"centers":[438,439,440,441],"tips":[659,1060,1461,1862,2263,2664,3065],"groups":[0,0,1,1,2,2,3],"rods":[["l0",0,442,125,659],["l1",0,843,141,1060],["l2",1,1244,133,1461],["l3",1,1645,117,1862],["l4",2,2046,380,2263],["l5",2,2447,387,2664],["l6",3,2848,130,3065],["a0",1,3249,438,3466],["b0",0,3650,439,3466],["a1",2,4050,439,4267],["b1",1,4451,440,4267],["a2",3,4851,440,5068],["b2",2,5252,441,5068]]},"5662":{"e":28614,"centers":[448,449,450,451],"tips":[669,1070,1471,1872,2273,2674,3075],"groups":[0,0,1,1,2,2,3],"rods":[["l0",0,452,400,669],["l1",0,853,9,1070],["l2",1,1254,170,1471],["l3",1,1655,181,1872],["l4",2,2056,187,2273],["l5",2,2457,409,2674],["l6",3,2858,173,3075],["a0",1,3259,448,3476],["b0",0,3660,449,3476],["a1",2,4060,449,4277],["b1",1,4461,450,4277],["a2",3,4861,450,5078],["b2",2,5262,451,5078]]},"6454":{"e":32583,"centers":[438,439,440,441,442],"tips":[660,1061,1462,1863,2264,2665,3066],"groups":[0,0,1,2,2,3,4],"rods":[["l0",0,443,125,660],["l1",0,844,141,1061],["l2",1,1245,133,1462],["l3",2,1646,117,1863],["l4",2,2047,380,2264],["l5",3,2448,387,2665],["l6",4,2849,130,3066],["a0",1,3250,438,3467],["b0",0,3651,439,3467],["a1",2,4051,439,4268],["b1",1,4452,440,4268],["a2",3,4852,440,5069],["b2",2,5253,441,5069],["a3",4,5653,441,5870],["b3",3,6054,442,5870]]},"6464":{"e":32678,"centers":[448,449,450,451,452],"tips":[670,1071,1472,1873,2274,2675,3076],"groups":[0,0,1,2,2,3,4],"rods":[["l0",0,453,400,670],["l1",0,854,9,1071],["l2",1,1255,170,1472],["l3",2,1656,181,1873],["l4",2,2057,187,2274],["l5",3,2458,409,2675],["l6",4,2859,173,3076],["a0",1,3260,448,3477],["b0",0,3661,449,3477],["a1",2,4061,449,4278],["b1",1,4462,450,4278],["a2",3,4862,450,5079],["b2",2,5263,451,5079],["a3",4,5663,451,5880],["b3",3,6064,452,5880]]},"7256":{"e":36647,"centers":[438,439,440,441,442,443],"tips":[661,1062,1463,1864,2265,2666,3067],"groups":[0,0,1,2,3,4,5],"rods":[["l0",0,444,125,661],["l1",0,845,141,1062],["l2",1,1246,133,1463],["l3",2,1647,117,1864],["l4",3,2048,380,2265],["l5",4,2449,387,2666],["l6",5,2850,130,3067],["a0",1,3251,438,3468],["b0",0,3652,439,3468],["a1",2,4052,439,4269],["b1",1,4453,440,4269],["a2",3,4853,440,5070],["b2",2,5254,441,5070],["a3",4,5654,441,5871],["b3",3,6055,442,5871],["a4",5,6455,442,6672],["b4",4,6856,443,6672]]},"7266":{"e":36742,"centers":[448,449,450,451,452,453],"tips":[671,1072,1473,1874,2275,2676,3077],"groups":[0,0,1,2,3,4,5],"rods":[["l0",0,454,400,671],["l1",0,855,9,1072],["l2",1,1256,170,1473],["l3",2,1657,181,1874],["l4",3,2058,187,2275],["l5",4,2459,409,2676],["l6",5,2860,173,3077],["a0",1,3261,448,3478],["b0",0,3662,449,3478],["a1",2,4062,449,4279],["b1",1,4463,450,4279],["a2",3,4863,450,5080],["b2",2,5264,451,5080],["a3",4,5664,451,5881],["b3",3,6065,452,5881],["a4",5,6465,452,6682],["b4",4,6866,453,6682]]}};
function readDrawing(n){
 let {centers,tips,groups:gr,rods:rows,e}=records[n],q=centers.length;
 const {ph,pm}=geometry({P:H},{P},Rlist.slice(0,q));
 const pts=Array(n),meta=Array(n),base=H.map((_,j)=>j===o?-1:j-(j>o)),edgesP=[];
 function point(i,p,info){check(i>=0&&i<n);if(pts[i])check(String(pts[i])===String(p));else{pts[i]=p;meta[i]=info}}
 base.forEach((i,j)=>{if(i>=0)point(i,ph[j],[j])});
 centers.forEach((i,k)=>point(i,pm[k][218],["hub",k]));
 const rods=rows.map(([tag,dir,lo,a,b])=>{
   const ids=list(402,j=>j===109?a:j===218?b:lo+j-(j>109)-(j>218&&tag[0]==="b"));
   for(let j=0;j<402;j++)point(ids[j],add(pts[a],pm[dir][j]),[tag,j]);
   for(let [i,j] of edges(PA))edgesP.push([ids[i],ids[j]]);
   return {tag,dir,ids}
 });
 check(pts.filter(Boolean).length===n&&String(gr)===String(groups(q)));
 let edgesH=edges(HA).filter(p=>!p.includes(o)).map(([i,j])=>[base[i],base[j]]);
 for(let i=0;i<7;i++){
  const r=rods[i];check(r.dir===gr[i]&&r.ids[109]===base[order[i]]&&r.ids[218]===tips[i]);
  edgesH.push([tips[i],centers[gr[i]]]);
 }
 for(let i=0;i<q-1;i++){
  let a=rods[7+i*2],b=rods[8+i*2];
  check(a.ids[109]===centers[i]&&b.ids[109]===centers[i+1]&&a.ids[218]===b.ids[218]&&a.dir===i+1&&b.dir===i);
 }
 check(edgesH.length+edgesP.length===e);
 return {pts,meta,base,edgesP,edgesH,rods,centers,tips}
}

function verifyDeletion(g,q,v,hdb,pdb){
 let m=g.meta[v],L=groups(q),h=orig,t=order.map(x=>h[x]),z=Array(q).fill(0),except=null,vec=null,cc=-1,bc=-1;
 if(m.length===1){
  let x=m[0];if(order.includes(x)){
   h=defect.get(x);z.fill(h[o]);t=order.map(y=>y===x?(h[o]^1):h[y])
  }else{
   if(!hdb||!hdb[x])return null;
   h=hdb[x];z.fill(h[o]);t=order.map(y=>h[y])
  }
 }else if(m[0]==="hub"){
  cc=m[1];z=z.map((_,i)=>i<cc?3:1)
 }else{
  let [tag,x]=m,j=Number(tag.slice(1)),kind=tag[0];
  if(kind==="l"){
   h=defect.get(order[j]);z.fill(h[o]);t=order.map(y=>h[y]);t[j]=h[o]^1;
  }else{
   z=z.map((_,i)=>i<=j?3:1);
   if(x===218)bc=j
  }
  if(x!==218){if(!pdb||!pdb[x])return null;except=tag;vec=pdb[x]}
 }
 return assign(g,h,z,t,except,vec,v,cc,bc)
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
function checkCols(G,c,k,skip=-1){
 return c.length===G.pts.length&&c.every((x,i)=>i===skip||(Number.isInteger(x)&&x>=0&&x<k))&&
  [G.edgesH,G.edgesP].every(es=>es.every(([i,j])=>i===skip||j===skip||c[i]!==c[j]))
}
function groups(q){return order.map((v,i)=>Math.floor(q*i/7))}
function boundary(g,q) {
 let n=g.pts.length,L=groups(q),flags=list(n,i=>0);
 for(let [i,j] of g.edgesH){flags[i]|=1;flags[j]|=1}
 for(let [i,j] of g.edgesP){flags[i]|=2;flags[j]|=2}
 let mixed=flags.flatMap((x,i)=>x===3?[i]:[]);
 check(mixed.length===14+q&&order.map(v=>g.base[v]).concat(g.centers,g.tips).every(i=>mixed.includes(i)));
 let c=Array(n).fill(-1);g.base.forEach((v,i)=>{if(v>=0)c[v]=orig[i]});
 for(let v of g.centers)c[v]=4;
 for(let r of g.rods){
  let u=c[r.ids[109]];check(u>=0);
  r.ids.forEach((v,j)=>{let color=colorsP[j]===0?u:colorsP[j]===u?0:colorsP[j];check(c[v]<0||c[v]===color);c[v]=color});
 }
 check(checkCols(g,c,5));
 // Each cut has two explicit available colours on the complementary sides.
 for(let k=0;k<q-1;k++)check(order.every((v,i)=>orig[v]!== (L[i]<=k?3:1)));
 let close=order.map(v=>defect.get(v));
 return {mixed,c,close}
}



function bothTests(g,q) {
 let L=groups(q),tests=[];
 for(let j=0;j<7;j++){
  let h=defect.get(order[j]),z=Array(q).fill(h[o]),t=order.map(v=>h[v]);
  const V=g.base[order[j]],T=g.tips[j],Z=g.centers[L[j]];
  let test=(v,type,c)=>{
   let fails=[];
   for(let [r,es] of [g.edgesH,g.edgesP].entries())for(let [a,b] of es)if(c[a]===c[b]){
    check((v===a||v===b)&&type===r);fails.push([a,b])
   }
   check(fails.length>0&&c.every(x=>x>=0&&x<4));
   tests.push({v,type,colour:c.join(""),fails})
  };
  let v=assign(g,h,z,t,null,null,T);v[T]=h[o];
  test(T,0,v);test(Z,0,v);
  let a=v.slice();a[Z]=[0,1,2,3].find(x=>t.every((u,r)=>L[r]!==L[j]||u!==x));if(a[Z]!==undefined)test(Z,1,a);
  let b=v.slice();b[T]^=1;test(T,1,b);
  let k=h.slice();k[order[j]]^=1;
  let tx=order.map(i=>k[i]);
  let r=assign(g,k,z,tx,null,null,V);r[V]=k[order[j]];
  test(V,0,r);r=r.slice();r[V]=h[order[j]];test(V,1,r)
 }
 return [...new Map(tests.map(t=>[t.v+"_"+t.type,t])).values()]
}

function assign(g,h,z,t,except=null,vec=null,skip=-1,centerCut=-1,bridgeCut=-1){
 let c=Array(g.pts.length).fill(-1);
 function put(i,x){if(i===skip)return;check(c[i]===-1||c[i]===x);c[i]=x}
 g.base.forEach((v,i)=>{if(v>=0)put(v,h[i])});
 g.centers.forEach((v,i)=>put(v,z[i]));
 g.tips.forEach((v,i)=>put(v,t[i]));
 for(let k=0;k<z.length-1;k++){
  let r=g.rods[7+2*k],m=r.ids[218];
  let col=bridgeCut===k? -1 : centerCut===k ? z[k+1] : except===r.tag ? z[k+1]:z[k];
  put(m,col)
 }
 for(let r of g.rods){
  let a=r.ids[109],b=r.ids[218],first=c[a],last=c[b];
  if(a===skip)first=last;if(b===skip)last=first;
  check(first>=0&&last>=0);
  let w=r.tag===except?vec:colorsP;
  let A=[w[109],w[218]],B=[first,last];
  check((A[0]===A[1])===(B[0]===B[1]));
  for(let x=0;x<4;x++){if(!A.includes(x))A.push(x);if(!B.includes(x))B.push(x)}
  for(let i=0;i<402;i++)if(r.ids[i]!==skip)put(r.ids[i],B[A.indexOf(w[i])])
 }
 check(checkCols(g,c,4,skip));return c
}

 let output=[];
 for(let q=2;q<=6;q++){
  let g=readDrawing(H.length+401*(5+2*q)),full=audit(g),before=stats(g);
  check(full.hits===0&&full.missing===0);
  const col=boundary(g,q),known=bothTests(g,q);
  const n=g.pts.length,tag=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
  if(process.argv.includes("--deletions")){
   let done=0;
   for(let v=0;v<n;v++)if(verifyDeletion(g,q,v,null,pdb))done++;
   check(done===n-H.length+8)
  }
  const del=g.rods.flatMap(r=>cuts.map(([a,b])=>[r.ids[a],r.ids[b]]));
  const gone=new Set(del.map(([i,j])=>tag(i,j)));
  check(gone.size===del.length);
  const Pfull=g.edgesP;
  g.edgesP=Pfull.filter(([a,b])=>!gone.has(tag(a,b)));
  check(g.edgesP.length+del.length===Pfull.length);
  const after=stats(g),spot=boundary(g,q),tests=bothTests(g,q);
  check(String(spot.mixed)===String(col.mixed)&&after.k===q+14);
  check(tests.length===2*after.k&&known.length===tests.length);
  check(before.vertex[before.k]===n-before.k&&before.edge[before.k]===full.e-7);
  check(JSON.stringify(before.junctions)===JSON.stringify(after.junctions));
  const entry={n,k:after.k,edges:full.e,deleted:del.length,remaining:full.e-del.length,before,after};
  output.push(entry);
  const data={entry,order,groups:groups(q),Rlist:Rlist.slice(0,q),H,P,base:g.base,rods:g.rods,
   centers:g.centers,tips:g.tips,grid1e10:g.pts,edgesH:g.edgesH,edgesP:g.edgesP,removedP:del,
   proper5:spot.c,incidentTests:tests};
  const fn=(old?"HP":"WHP")+n;
  fs.writeFileSync(fn+"-trim.json",JSON.stringify(data));
  outputGraph(fn+"-all",n,g.edgesH.concat(Pfull));outputGraph(fn+"-trim",n,g.edgesH.concat(g.edgesP))
 }
 return output
}
const results=[...runSeries(true),...runSeries(false)];
fs.writeFileSync("junction-audit.json",JSON.stringify(results,null,2));
console.log(results.map(({n,k,edges,deleted,remaining})=>[n,k,edges,deleted,remaining]))

