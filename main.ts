import fs from'node:fs'
const E=c=>({e:c}),VE=E('#VALUE!'),NE=E('#NUM!'),NA=E('#N/A'),DE=E('#DIV/0!'),M=Math,er=v=>v&&v.e,fin=x=>isFinite(x)?x:NE
const TR=/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)|([A-Za-z_][\w.]*)|([<>=]{1,2}|[-+*/^&%(),]))/y
const NR=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/
let T,J,C,Fs,Ng
const cc=s=>[s.charCodeAt(0)-64,+s.slice(1)]
const AC=(a,l,h)=>{if(a.length<l||a.length>h)throw VE}
function N(v){if(typeof v=='boolean')return+v;if(typeof v!='string'){if(er(v))throw v;return v??0}let m=NR.exec(v);if(!m)throw VE;return+m[1]/(m[2]?100:1)}
function Tx(v){if(typeof v=='string')return v;if(v!==+v){if(er(v))throw v;return v==null?'':v?'TRUE':'FALSE'}return''+ +v.toPrecision(15)}
function B(v){if(er(v))throw v;if(v==null)return false;if(typeof v!='string')return v;let u=v.toUpperCase();if(u=='TRUE')return true;if(u=='FALSE')return false;throw VE}
const rk=v=>v===+v?0:typeof v=='string'?1:2
const D=y=>y===+y?0:typeof y=='string'?'':false
function A(a,b){a===null&&(a=D(b));b===null&&(b=D(a));let x=rk(a)-rk(b);if(x)return M.sign(x);if(rk(a)==1){let s=a.toLowerCase(),t=b.toLowerCase();return(s>t)-(s<t)}return(a>b)-(a<b)}
const WI=a=>M.trunc(N(V(a)))
const Y=k=>{let x=C[k];if(!x||!x[0])return x?x[2]:null;if(x[4])return E('#CIRC!');if(x[2]===null)try{(x[2]=V(x[1]))===null&&(x[2]=0)}catch(e){x[2]=e}return x[2]}
const Q=a=>Array.isArray(a)&&(a[0]==4||a[0]==5)?a.slice(1):null
const RC=(q,f)=>{for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)f(r*32+c)}
const G=q=>{let o=[];RC(q,k=>o.push(Y(k)));return o}
const EA=(a,f,g)=>{for(let n of a){let q=Q(n);if(q)f(q);else g(n)}}
function U(a){let o=[];EA(a,q=>{for(let v of G(q)){if(er(v))throw v;v===+v&&o.push(v)}},n=>o.push(N(V(n))));return o}
function L(v,l,t){let f=-1,w=rk(v);for(let k in l){let x=l[k];if(x==null||er(x)||rk(x)!=w)continue;let o=A(x,v);if(!t){if(!o)return+k}else if(o*t<=0)f=+k;else break}return f}
function H(a,l){AC(a,1,2);let t=Tx(V(a[0]));let n=a.length==2?WI(a[1]):1;if(n<0)throw VE;return l?t.slice(0,n):n==0?'':t.slice(-n)}
function P(a,k){AC(a,1,1);let n=M.floor(N(V(a[0])));if(n<61||n>2958465)throw NE;let d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]}
const Sm=x=>x.reduce((s,v)=>s+v,0)
const MM=(x,g)=>x.reduce((m,v)=>g(v,m)?v:m,x[0]??0)
const LV=(a,l,h)=>{AC(a,l,h);let v=V(a[0]);if(er(v))throw v;if(v==null)throw NA;let q=Q(a[1]);if(!q)throw VE;return[v,q]}
const F={
SUM:a=>fin(Sm(U(a))),
AVERAGE:a=>{let x=U(a);return x.length?fin(Sm(x)/x.length):DE},
MIN:a=>MM(U(a),(x,y)=>x<y),
MAX:a=>MM(U(a),(x,y)=>x>y),
COUNT:a=>{let n=0;EA(a,q=>{for(let v of G(q))n+=v===+v},q=>{let v=V(q);if(v===+v||typeof v=='boolean'||typeof v=='string'&&NR.exec(v))n++});return n},
IF:a=>{AC(a,2,3);let c=B(V(a[0]));if(c)return V(a[1]);return a.length==3?V(a[2]):false},
VLOOKUP:a=>{let r=LV(a,3,4),v=r[0],q=r[1];let c=WI(a[2]);let p=a.length<4||B(V(a[3]));if(c<1)throw VE;if(c>q[2]-q[0]+1)throw E('#REF!');let k=L(v,G([q[0],q[1],q[0],q[3]]),p?1:0);if(k<0)return NA;return Y((q[1]+k)*32+q[0]+c-1)},
INDEX:a=>{AC(a,2,3);let q=Q(a[0]);if(!q)throw VE;let r=WI(a[1]),c=a.length==3?WI(a[2]):1;if(a.length==2&&q[1]==q[3]&&q[2]>q[0]){c=r;r=1}if(r<1||c<1)throw VE;if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)throw E('#REF!');return Y((q[1]+r-1)*32+q[0]+c-1)},
MATCH:a=>{let r=LV(a,2,3),v=r[0],q=r[1];let t=M.sign(a.length==3?WI(a[2]):1);if(q[1]!=q[3]&&q[0]!=q[2])throw NA;let k=L(v,G(q),t);return k<0?NA:k+1},
CONCAT:a=>{let s='';EA(a,q=>RC(q,v=>s+=Tx(Y(v))),n=>s+=Tx(V(n)));return s},
LEFT:a=>H(a,1),RIGHT:a=>H(a,0),
LEN:a=>{AC(a,1,1);return Tx(V(a[0])).length},
DATE:a=>{AC(a,3,3);let p=a.map(WI);if(p[0]<1900||p[0]>9999)throw NE;let s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;if(s<61||s>2958465)throw NE;return s},
YEAR:a=>P(a,0),MONTH:a=>P(a,1),DAY:a=>P(a,2)}
function V(n){
if(!Array.isArray(n))return n
switch(n[0]){
case 4:return Y(n[2]*32+n[1])
case 5:case 6:return n[0]==5?VE:E('#NAME?')
case 2:return n[1]=='+'?V(n[2]):n[1]=='%'?N(V(n[2]))/100:-N(V(n[2]))
case 1:{let f=F[n[1]];return f?f(n[2]):E('#NAME?')}
case 0:{let o=n[1],a=V(n[2]),b=V(n[3]);if(o=='&')return Tx(a)+Tx(b);if(o[0]>='<'&&o[0]<='>'){if(er(a))throw a;if(er(b))throw b;let c=A(a,b);return{'=':c==0,'<>':c!=0,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[o]}let x=N(a),y=N(b);if(o=='/')return y==0?DE:fin(x/y);if(o!='^')return fin(o=='+'?x+y:o=='-'?x-y:x*y);if(x==0&&y==0)return NE;if(x==0&&y<0)return DE;let p=M.pow(x,y);return isNaN(p)?NE:fin(p)}}}
function tk(s){
T=[];let i=0,m;s=s.trim();TR.lastIndex=0
while(i<s.length){
TR.lastIndex=i;m=TR.exec(s)
if(!m)throw 0
i=TR.lastIndex
let k=1;while(m[k]===undefined)k++
T.push([k-1,[v=>+v,v=>v.slice(1,-1).replace(/""/g,'"'),v=>v.replaceAll('$',''),v=>v.toUpperCase(),v=>v][k-1](m[k])])}}
const io=v=>{let t=T[J];return t&&t[0]==4&&t[1]==v}
const bn=(nx,op)=>()=>{let a=nx();while(T[J]&&op.includes(T[J][1])){a=[0,T[J++][1],a,nx()]}return a}
function pr(){
let t=T[J++]
if(!t)throw 0
if(t[0]<2)return t[1]
if(t[0]==2){let p=t[1].split(':'),a=cc(p[0]),b=p[1]&&cc(p[1]);if(!b){let n=[4,a[0],a[1],a[0],a[1]];Ng.push(n);return n}let n=[5,M.min(a[0],b[0]),M.min(a[1],b[1]),M.max(a[0],b[0]),M.max(a[1],b[1])];Ng.push(n);return n}
if(t[0]==3){
if(io('(')){J++;let a=[];if(!io(')'))do{a.push(cm())}while(io(',')&&J++);if(!io(')'))throw 0;J++;return[1,t[1],a]}
if(t[1]=='TRUE'||t[1]=='FALSE')return t[1][0]=='T'
return[6,t[1]]}
if(t[1]=='('){let a=cm();if(!io(')'))throw 0;J++;return a}
throw 0}
function un(){let a=io('-')||io('+')?[2,T[J++][1],un()]:pr();while(io('%')){J++;a=[2,'%',a]}return a}
let cm=un;for(let o of['^','*/','+-','&','<=<>='])cm=bn(cm,o)
function pf(s){Ng=[];tk(s);J=0;let a=cm();if(J<T.length)throw 0;return a}
const DP=k=>{let x=C[k],d=x[3];if(d)return d;d=new Set();let f=kk=>C[kk]&&C[kk][0]&&d.add(kk);for(let q of x[5])RC(q.slice(1),f);return x[3]=[...d]}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output'
for(let i=1;i<11;i++){let id='i0'+(100+i+'').slice(1);try{
let txt=fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')
C=[];Fs=[]
for(let ln of txt.split('\n')){
if(!ln)continue
let[a,ct]=ln.split('\t'),g=cc(a),k=g[1]*32+g[0]
if(ct[0]=='='){C[k]=[1,pf(ct.slice(1)),null,null,0,Ng,a];Fs.push(k)}
else{let v=ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?+ct:ct;C[k]=[0,0,v]}}
for(let k of Fs){
let x=C[k],seen=new Set([k]),st=[...DP(k)],cir=false
while(st.length){let kk=st.pop();if(kk==k){cir=true;break}if(seen.has(kk))continue;seen.add(kk);st.push(...DP(kk))}
x[4]=cir}
let out=''
for(let k of Fs){let v=Y(k);out+=C[k][6]+'\t'+(er(v)?v.e:v===true?'TRUE':v===false?'FALSE':typeof v=='string'?JSON.stringify(v):''+v)+'\n'}
fs.mkdirSync(O+'/'+id,{recursive:true})
fs.writeFileSync(O+'/'+id+'/values.txt',out)
}catch{}}
