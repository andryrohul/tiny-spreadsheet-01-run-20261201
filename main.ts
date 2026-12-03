// Tiny spreadsheet evaluator.
import * as fs from "node:fs";
const er=(c)=>({e:c}),ie=(v)=>!!(v&&v.e!==undefined);
const DIV="#DIV/0!",VAL="#VALUE!",REF="#REF!",NAME="#NAME?",NA="#N/A",NUM="#NUM!",CIRC="#CIRC!";
const NR=/^([+-]?(?:\d+(?:\.\d+)?|\.\d+)(?:[eE][+-]?\d+)?)(%?)$/;
const qN=(v)=>typeof v=="number",qS=(v)=>typeof v=="string",qB=(v)=>typeof v=="boolean";
function tn(v){if(ie(v))throw v;if(qN(v))return v;if(qB(v))return v?1:0;if(v===null)return 0;const m=NR.exec(v.trim());if(!m)throw er(VAL);return m[2]?+m[1]/100:+m[1]}
function tt(v){if(ie(v))throw v;if(qS(v))return v;if(v===null)return"";if(qB(v))return v?"TRUE":"FALSE";return String(Number(v.toPrecision(15)))}
function tb(v){if(ie(v))throw v;if(qB(v))return v;if(v===null)return false;if(qN(v))return v!==0;const t=v.toUpperCase();if(t=="TRUE"||t=="FALSE")return t=="TRUE";throw er(VAL)}
const ti=(v)=>Math.trunc(tn(v));
function cp(a,b){if(a===null&&b===null)return 0;const rk=(v)=>qN(v)?0:qS(v)?1:2,df=(v,o)=>v===null?[0,"",false][rk(o)]:v,s=(x,y)=>x<y?-1:x>y?1:0;a=df(a,b);b=df(b,a);const ra=rk(a),rb=rk(b);return ra!=rb?ra-rb:ra==0?s(a,b):ra==1?s(a.toLowerCase(),b.toLowerCase()):a==b?0:a?1:-1}
function tk(s){return[...s.matchAll(/("(?:[^"]|"")*")|(\d+(?:\.\d+)?)|(\$?[A-Za-z]+\$?\d*)|(<=|>=|<>|[-+*/^%&=<>(),:])/g)].map((m)=>m[3]?m[3].replace(/\$/g,"").toUpperCase():m[0])}
const BP={"=":1,"<>":1,"<":1,">":1,"<=":1,">=":1,"&":2,"+":3,"-":3,"*":4,"/":4,"^":5};
function ps(t){let p=0;const at=(v)=>t[p]==v;
function ex(m){let l=sg();while(at("%"))p++,l=["%",l];for(;;){const x=t[p],b=BP[x];if(!b||b<m)return l;p++;l=[x,l,ex(b+1)]}}
function sg(){return at("-")?(p++,["-",sg()]):at("+")?(p++,sg()):pr()}
function pr(){const x=t[p++];if(x===undefined)return er(VAL);if(x[0]=='"')return x.slice(1,-1).replace(/""/g,'"');if(!isNaN(+x))return +x;
if(x=="("){const e=ex(1);p++;return e}
if(/^[A-Z]\d+$/.test(x)){const a=cr(x);if(at(":")){p++;return[...a,...cr(t[p++]),0]}return[...a,...a,1]}
if(at("(")){p++;const as=[];if(!at(")"))do as.push(ex(1));while(at(",")&&++p);p++;return[x,as]}
return x=="TRUE"?true:x=="FALSE"?false:er(NAME)}
return ex(1)}
const cr=(s)=>[s.charCodeAt(0)-65,+s.slice(1)],rn=(c,r)=>String.fromCharCode(65+c)+r;
let SH;
function V(x){const v=Array.isArray(x)?(x[4]?SH.get(rn(x[0],x[1])):er(VAL)):x;if(ie(v))throw v;return v}
function co(x){if(!Array.isArray(x))return null;const c0=Math.min(x[0],x[2]),c1=Math.max(x[0],x[2]),r0=Math.min(x[1],x[3]),r1=Math.max(x[1],x[3]),vs=[];for(let r=r0;r<=r1;r++)for(let c=c0;c<=c1;c++)vs.push(SH.get(rn(c,r)));vs.w=c1-c0+1;vs.h=r1-r0+1;return vs}
function lk(L,v,ty){let f=-1;for(let i=0;i<L.length;i++){const c=L[i];if(c===null||ie(c)||typeof c!=typeof v)continue;const d=cp(c,v);if(ty==0?d==0:ty==1?d<=0:d>=0){if(ty==0)return i;f=i}else if(ty)break}return f}
function scan(A,f){for(const a of A){const rc=co(a);if(rc)for(const v of rc)f(v,1);else f(V(a),0)}}
const BS={}; // busy sentinel
class Sh{constructor(){this.c=new Map();this.m=new Map()}
mc(){ // pre-mark self-including formulas as #CIRC!
for(const[ref,cell]of this.c){if(!cell.toks)continue;const[oc,orw]=cr(ref),t=cell.toks,btw=(v,a,b)=>v>=Math.min(a,b)&&v<=Math.max(a,b);
for(let i=0;i<t.length;i++){if(!/^[A-Z]\d+$/.test(t[i]))continue;
if(t[i+1]==":"&&/^[A-Z]\d+$/.test(t[i+2]||"")){const a=cr(t[i]),b=cr(t[i+2]);if(btw(oc,a[0],b[0])&&btw(orw,a[1],b[1])){this.m.set(ref,er(CIRC));break}i+=2}
else if(t[i]==ref){this.m.set(ref,er(CIRC));break}}}}
get(ref){const{m,c}=this;if(m.has(ref)){const w=m.get(ref);return w===BS?er(CIRC):w}const cell=c.get(ref);let v;
if(!cell)v=null;else if(!cell.toks)v=cell.v;
else{SH=this;m.set(ref,BS);try{v=V(ev(ps(cell.toks)))}catch(e){v=e}}
m.set(ref,v);return v}}
function ev(x){if(!Array.isArray(x))return x;if(qN(x[0]))return x;const h=x[0];
if(x.length==2&&(h=="-"||h=="%")){const n=tn(V(ev(x[1])));return h=="-"?-n:n/100}
if(BP[h]){const l=V(ev(x[1])),r=V(ev(x[2]));if(h=="&")return tt(l)+tt(r);if(BP[h]==1){const c=cp(l,r);return h=="="?c==0:h=="<>"?c!=0:h=="<"?c<0:h==">"?c>0:h=="<="?c<=0:c>=0}const a=tn(l),b=tn(r);if(h=="/"&&b==0)throw er(DIV);if(h=="^"&&a==0&&b<=0)throw er(b==0?NUM:DIV);const z=h=="+"?a+b:h=="-"?a-b:h=="*"?a*b:h=="/"?a/b:Math.pow(a,b);if(!Number.isFinite(z))throw er(NUM);return z}
return fc(h,x[1])}
function fc(n,an){
if(n=="IF")return tb(V(ev(an[0])))?ev(an[1]):an.length==3?ev(an[2]):false;
const A=an.map((a)=>{try{return ev(a)}catch(e){return e}});
switch(n){
case"SUM":case"AVERAGE":case"MIN":case"MAX":{const ns=[];scan(A,(v,rf)=>{if(ie(v))throw v;rf?(qN(v)&&ns.push(v)):ns.push(tn(v))});
if(n=="MIN"||n=="MAX")return ns.length?Math[n=="MIN"?"min":"max"](...ns):0;
let s=0;for(const x of ns)s+=x;if(n=="SUM")return s;if(!ns.length)throw er(DIV);return s/ns.length}
case"COUNT":{let c=0;for(const a of A){const rc=co(a);if(rc){for(const v of rc)if(qN(v))c++}else if(!ie(a)&&(qN(a)||qB(a)||(qS(a)&&NR.test(a.trim()))))c++}return c}
case"VLOOKUP":case"MATCH":{const v=V(A[0]);const rc=co(A[1]);if(!rc)throw er(VAL);
if(n=="MATCH"){let ty=1;if(A.length==3)ty=Math.sign(ti(V(A[2])));const i=lk(rc,v,ty);return i<0?er(NA):i+1}
const col=ti(V(A[2]));let ap=true;if(A.length==4)ap=tb(V(A[3]));if(col>rc.w)throw er(REF);const row=lk(rc.filter((_,i)=>!(i%rc.w)),v,ap?1:0);return row<0?er(NA):rc[row*rc.w+col-1]}
case"INDEX":{const rc=co(A[0]);if(!rc)throw er(VAL);let row=ti(V(A[1])),col=1;if(A.length==3)col=ti(V(A[2]));else if(rc.h==1&&rc.w>1){col=row;row=1}if(row<1||col<1)throw er(VAL);if(row>rc.h||col>rc.w)throw er(REF);return rc[(row-1)*rc.w+col-1]}
case"CONCAT":{let out="";scan(A,(v)=>{out+=tt(v)});return out}
case"LEFT":case"RIGHT":case"LEN":{const t=tt(V(A[0]));if(n=="LEN")return t.length;let m=1;if(A.length==2)m=ti(V(A[1]));return n=="LEFT"?t.slice(0,m):t.slice(Math.max(0,t.length-m))}
case"DATE":{const p=A.map((a)=>ti(V(a)));const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;if(s<61||s>2958465)throw er(NUM);return s}
case"YEAR":case"MONTH":case"DAY":{const s=Math.floor(tn(V(A[0])));if(s<61||s>2958465)throw er(NUM);const d=new Date((s-25569)*864e5);return n=="YEAR"?d.getUTCFullYear():n=="MONTH"?d.getUTCMonth()+1:d.getUTCDate()}
default:throw er(NAME)}}
function ld(text){const sheet=new Sh(),fl=[];for(const line of text.split("\n")){if(!line)continue;const tab=line.indexOf("\t"),ref=line.slice(0,tab),ct=line.slice(tab+1);
if(ct[0]=="="){sheet.c.set(ref,{toks:tk(ct.slice(1))});fl.push(ref)}
else sheet.c.set(ref,{v:ct[0]=="'"?ct.slice(1):ct=="TRUE"?true:ct=="FALSE"?false:/^-?\d+(\.\d+)?$/.test(ct)?+ct:ct})}
sheet.mc();return{sheet,formulas:fl}}
const inD=process.env.MAKEFUN_INPUT_DIR??"/input",outD=process.env.MAKEFUN_OUTPUT_DIR??"/output";
for(const id of fs.readdirSync(inD)){const wb=inD+"/"+id+"/workbook.txt";if(!fs.existsSync(wb))continue;const{sheet,formulas}=ld(fs.readFileSync(wb,"utf8"));fs.mkdirSync(outD+"/"+id,{recursive:true});const body=formulas.map((r)=>{const v=sheet.get(r);return r+"\t"+(ie(v)?v.e:v===null?"0":qN(v)?String(v):qB(v)?(v?"TRUE":"FALSE"):JSON.stringify(v))}).join("\n");fs.writeFileSync(outD+"/"+id+"/values.txt",body?body+"\n":"")}
