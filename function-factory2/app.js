/* ================= 函数加工厂 · 3D 场景 / 交互 / 规则引擎 ================= */
(function () {
'use strict';

const T = window.THREE;
const $ = (s) => document.querySelector(s);
const loadEl = $('#loading');
if (!T) { loadEl.textContent = '3D 引擎未载入，请确认 vendor/three.min.js 存在'; return; }

/* ---------------- 常量 ---------------- */
const BELT   = { y: 0.62, top: 0.70, halfW: 1.05, minX: -9.4, maxX: 9.4 };
const BLOCK_Y = 1.12;                 // 料架 / 产品台上物件的中心高度（与带面相平）
const RAW_TOP = BELT.top + 0.46;      // 物件在带面上的中心高度
const RAW_Y   = 1.16;                 // 拖拽平面高度
let TRAY_X = 4.90, PROD_X = -3.00;   // 右侧原料区 / 左侧产品区（收拢，避免越出视口）
let TRAY_Z = 3.15;                    // 木板前移，落到传送带「前面」，不再悬在带子上方
let TRAY_SCALE = 1;
const SLOT_X = [-1.32, -0.44, 0.44, 1.32];   // 只摆 4 块原料，间距拉开看得清
const P = { cream: 0xe9dfc8, cream2: 0xd5e6df, navy: 0x22374c, deep: 0x1e3344,
            amber: 0xdfa85a, mint: 0x8fc9bd, wood: 0xd6b183, steel: 0xa9bfc9 };

/* ---------------- 小工具 ---------------- */
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const lerp  = (a, b, t) => a + (b - a) * t;
const esc = (s) => String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
const escAttr = (s) => esc(s).replace(/"/g,'&quot;');
const fmt = (n) => {
  if (typeof n === 'string') return n;
  if (!isFinite(n)) return '∞';
  if (Number.isInteger(n)) return String(n);
  return String(Math.round(n * 100) / 100);
};
const isNumericRaw = (s) => {
  const t = String(s).trim();
  return t !== '' && isFinite(Number(t));
};
function wrapLabel(s, max){
  s = String(s);
  if (s.length <= max) return s;
  const cut = Math.ceil(s.length / 2);
  let idx = cut;
  for (const ch of ['+','−','-','=',' ',')']) {
    const p = s.lastIndexOf(ch, cut + 4);
    if (p > cut - 7 && p < cut + 7) { idx = p + 1; break; }
  }
  return s.slice(0, idx) + '\n' + s.slice(idx);
}

/* ---------------- 表达式解析器（高中数学写法 → AST） ---------------- */
const FUNCS = {
  sqrt:{f:Math.sqrt}, abs:{f:Math.abs}, sin:{f:Math.sin}, cos:{f:Math.cos},
  tan:{f:Math.tan}, ln:{f:Math.log}, log:{f:(v)=>Math.log(v)/Math.LN10},
  exp:{f:Math.exp}, floor:{f:Math.floor}, sign:{f:Math.sign},
  arcsin:{f:Math.asin}, arccos:{f:Math.acos}, arctan:{f:Math.atan}
};
function tokenizeExpr(s){
  const out=[]; let i=0;
  while(i<s.length){
    const c=s[i];
    if(/[0-9.]/.test(c)){
      let j=i; while(j<s.length&&/[0-9.]/.test(s[j])) j++;
      const v=parseFloat(s.slice(i,j));
      if(!isFinite(v)) throw new Error('数字写得不对');
      out.push({t:'num',v}); i=j; continue;
    }
    if(/[a-zA-Z]/.test(c)){
      let j=i; while(j<s.length&&/[a-zA-Z]/.test(s[j])) j++;
      out.push({t:'id',v:s.slice(i,j)}); i=j; continue;
    }
    if(c==='^'){ out.push({t:'op',v:'^'}); i++; continue; }
    if(c==='+'||c==='-'||c==='*'||c==='/'){ out.push({t:'op',v:c}); i++; continue; }
    if(c==='('){ out.push({t:'lp'}); i++; continue; }
    if(c===')'){ out.push({t:'rp'}); i++; continue; }
    if(c==='|'){ out.push({t:'bar'}); i++; continue; }
    throw new Error('不认识的字符「'+c+'」');
  }
  let barOpen=false;
  out.forEach(t=>{ if(t.t==='bar'){ t.open=!barOpen; barOpen=!barOpen; } });
  const r=[];
  for(let k=0;k<out.length;k++){
    const cur=out[k];
    if(k>0){
      const a=out[k-1], b=cur;
      const aEnd = a.t==='num'||a.t==='id'||a.t==='rp'||(a.t==='bar'&&!a.open);
      const bStart= b.t==='num'||b.t==='id'||b.t==='lp'||(b.t==='bar'&&b.open);
      const skip = a.t==='id' && FUNCS[a.v.toLowerCase()] && b.t==='lp';
      if(aEnd&&bStart&&!skip) r.push({t:'op',v:'*'});
    }
    r.push(cur);
  }
  return r;
}
function parseFormula(src){
  let s=String(src||'').trim();
  if(!s) throw new Error('式子还是空的');
  s=s.replace(/−/g,'-').replace(/×/g,'*').replace(/·/g,'*').replace(/÷/g,'/')
     .replace(/²/g,'^2').replace(/³/g,'^3')
     .replace(/\[/g,'(').replace(/\]/g,')').replace(/\{/g,'(').replace(/\}/g,')')
     .replace(/\s+/g,'').replace(/π/g,'pi');
  s=s.replace(/√\s*(\([^()]*\)|[0-9.]+|[a-zA-Z]+)/g,(m,a)=>'sqrt('+a+')');
  const tok=tokenizeExpr(s);
  let i=0;
  const peek=()=>tok[i], take=()=>tok[i++];
  function pExpr(){
    let n=pTerm();
    while(peek()&&peek().t==='op'&&(peek().v==='+'||peek().v==='-')){
      const op=take().v; n={k:op,a:n,b:pTerm()};
    }
    return n;
  }
  function pTerm(){
    let n=pUnary();
    while(peek()&&peek().t==='op'&&(peek().v==='*'||peek().v==='/')){
      const op=take().v; n={k:op,a:n,b:pUnary()};
    }
    return n;
  }
  function pUnary(){
    if(peek()&&peek().t==='op'&&(peek().v==='-'||peek().v==='+')){
      const op=take().v; return {k:op==='-'?'neg':'pos',a:pUnary()};
    }
    return pPower();
  }
  function pPower(){
    let n=pAtom();
    if(peek()&&peek().t==='op'&&peek().v==='^'){ take(); n={k:'^',a:n,b:pUnary()}; }
    return n;
  }
  function pAtom(){
    const t=take();
    if(!t) throw new Error('式子没写完整');
    if(t.t==='num') return {k:'num',v:t.v};
    if(t.t==='id'){
      const name=t.v.toLowerCase();
      if(name==='x') return {k:'x'};
      if(name==='pi') return {k:'num',v:Math.PI,tex:'\\pi'};
      if(name==='e')  return {k:'num',v:Math.E,tex:'e'};
      if(FUNCS[name]){
        if(peek()&&peek().t==='lp'){
          take(); const a=pExpr();
          if(!peek()||peek().t!=='rp') throw new Error(name+' 的括号没合上');
          take(); return {k:'fn',fn:name,a};
        }
        throw new Error(name+' 后面要跟括号，如 '+name+'(x)');
      }
      throw new Error('不认识的字母「'+t.v+'」');
    }
    if(t.t==='lp'){
      const a=pExpr();
      if(!peek()||peek().t!=='rp') throw new Error('括号没合上');
      take(); return {k:'grp',a};
    }
    if(t.t==='bar'){
      const a=pExpr();
      if(!peek()||peek().t!=='bar') throw new Error('绝对值 | | 没配对');
      take(); return {k:'fn',fn:'abs',a};
    }
    throw new Error('这里不该出现这个符号');
  }
  const root=pExpr();
  if(i<tok.length) throw new Error('式子中间好像多了一截');
  return root;
}
function evalNode(n,x){
  switch(n.k){
    case 'num': return n.v;
    case 'x':   return x;
    case 'grp': case 'pos': return evalNode(n.a,x);
    case 'neg': return -evalNode(n.a,x);
    case '+':   return evalNode(n.a,x)+evalNode(n.b,x);
    case '-':   return evalNode(n.a,x)-evalNode(n.b,x);
    case '*':   return evalNode(n.a,x)*evalNode(n.b,x);
    case '/': {
      const d=evalNode(n.b,x);
      if(Math.abs(d)<1e-9) throw {reason:'分母不能为 0'};
      return evalNode(n.a,x)/d;
    }
    case '^': {
      const b=evalNode(n.a,x), e=evalNode(n.b,x);
      const r=Math.pow(b,e);
      if(!isFinite(r)) throw {reason:'这个幂在这里算不出来'};
      return r;
    }
    case 'fn': {
      const v=evalNode(n.a,x);
      if(n.fn==='sqrt' && v<0) throw {reason:'根号里不能是负数'};
      if((n.fn==='ln'||n.fn==='log') && v<=0) throw {reason:'对数的真数必须大于 0'};
      if((n.fn==='arcsin'||n.fn==='arccos') && (v<-1||v>1)) throw {reason:'反正弦 / 反余弦要求 −1 ≤ x ≤ 1'};
      if(n.fn==='tan' && Math.abs(Math.cos(v))<1e-9) throw {reason:'这个角度正切无定义'};
      const r=FUNCS[n.fn].f(v);
      if(!isFinite(r)) throw {reason:'这个式子在这里算不出来'};
      return r;
    }
  }
  return NaN;
}
function mathNode(n,sym){
  const w=(a)=>mathNode(a,sym);
  switch(n.k){
    case 'num': return n.tex ? (n.tex==='\\pi'?'π':n.tex) : fmt(n.v);
    case 'x':   return sym;
    case 'grp': return '('+w(n.a)+')';
    case 'pos': return w(n.a);
    case 'neg': return '−'+w(n.a);
    case '+':   return w(n.a)+' + '+w(n.b);
    case '-':   return w(n.a)+' − '+w(n.b);
    case '*': {
      const A=w(n.a), B=w(n.b);
      if(/^\d+(\.\d+)?$/.test(A) && /^[a-zA-Z(√|]/.test(B)) return A+B;
      return A+'·'+B;
    }
    case '/':   return w(n.a)+' / '+w(n.b);
    case '^': {
      const A=w(n.a), B=w(n.b);
      if(B==='2') return A+'²';
      if(B==='3') return A+'³';
      return A+'^('+B+')';
    }
    case 'fn': {
      const A=w(n.a);
      if(n.fn==='sqrt') return '√('+A+')';
      if(n.fn==='abs')  return '|'+A+'|';
      return n.fn+'('+A+')';
    }
  }
  return '';
}
function texNode(n,sym){
  const w=(a)=>texNode(a,sym);
  switch(n.k){
    case 'num': return n.tex ? n.tex : fmt(n.v);
    case 'x':   return sym;
    case 'grp': return '\\left('+w(n.a)+'\\right)';
    case 'pos': return w(n.a);
    case 'neg': return '-'+w(n.a);
    case '+':   return w(n.a)+' + '+w(n.b);
    case '-':   return w(n.a)+' - '+w(n.b);
    case '*': {
      const A=w(n.a), B=w(n.b);
      if(/^\d+(\.\d+)?$/.test(A)) return A+' '+B;
      return A+' \\cdot '+B;
    }
    case '/':   return '\\frac{'+w(n.a)+'}{'+w(n.b)+'}';
    case '^':   return w(n.a)+'^{'+w(n.b)+'}';
    case 'fn': {
      const A=w(n.a);
      if(n.fn==='sqrt') return '\\sqrt{'+A+'}';
      if(n.fn==='abs')  return '\\left|'+A+'\\right|';
      const fnMap={sin:'\\sin',cos:'\\cos',tan:'\\tan',ln:'\\ln',log:'\\log',exp:'e',
                   arcsin:'\\arcsin',arccos:'\\arccos',arctan:'\\arctan',floor:'\\lfloor',sign:'\\operatorname{sgn}'};
      return (fnMap[n.fn]||n.fn)+'\\left('+A+'\\right)';
    }
  }
  return '';
}
function domainFeats(root){
  const out=[];
  (function walk(n){
    if(!n) return;
    if(n.k==='/') out.push('分母不能为 0');
    if(n.k==='fn'){
      if(n.fn==='sqrt') out.push('根号里 ≥ 0');
      if(n.fn==='ln'||n.fn==='log') out.push('对数真数 > 0');
      if(n.fn==='tan') out.push('正切要有定义');
    }
    walk(n.a); walk(n.b);
  })(root);
  return Array.from(new Set(out));
}
function buildCustomRule(src,label){
  const root=parseFormula(src);
  const tex=texNode(root,'x');
  const short=mathNode(root,'x');
  const feats=domainFeats(root);
  return {
    id:'custom', name:label||'自定义', tex, short,
    desc:'你自己写的加工说明书', tags:[short,'→ y'],
    subst:(sym)=>mathNode(root,'('+sym+')'),
    eval:(x)=>{
      try{
        const y=evalNode(root,x);
        if(!isFinite(y)) return {ok:false,reason:'这个 x 算不出有限的数'};
        return {ok:true,y:Math.round(y*100)/100};
      }catch(e){ return {ok:false,reason:(e&&e.reason)||'这个 x 不在定义域里'}; }
    },
    domainText:feats.length?feats.join('；'):'',
    process:(x,y)=>`<span class="math">${esc(mathNode(root,'('+fmt(x)+')'))}</span> = <em>${fmt(y)}</em>`
  };
}

/* ---------------- 函数规则库（tex 给 MathJax，short 给 3D 铭牌） ---------------- */
const RULES = [
  { id:'linear', name:'一次函数', tex:'2x+1', short:'2x+1', desc:'把 x 乘 2，再加 1', tags:['2x+1','→ y'],
    subst:(s)=>`2(${s})+1`, domainText:'',
    eval:(x)=>({ok:true,y:2*x+1}), process:(x,y)=>`2 × ${fmt(x)} + 1 = <em>${fmt(y)}</em>` },
  { id:'square', name:'二次函数', tex:'x^{2}', short:'x²', desc:'把 x 自己乘自己', tags:['x²','→ y'],
    subst:(s)=>`(${s})²`, domainText:'',
    eval:(x)=>({ok:true,y:x*x}), process:(x,y)=>`(${fmt(x)})<sup>2</sup> = <em>${fmt(y)}</em>` },
  { id:'poly', name:'二次式', tex:'x^{2}-2x+1', short:'(x−1)²', desc:'其实就是 (x − 1)²', tags:['(x−1)²','→ y'],
    subst:(s)=>`(${s})² − 2(${s}) + 1`, domainText:'',
    eval:(x)=>({ok:true,y:x*x-2*x+1}), process:(x,y)=>`(${fmt(x)})<sup>2</sup> − 2 × ${fmt(x)} + 1 = <em>${fmt(y)}</em>` },
  { id:'abs', name:'绝对值', tex:'|x|', short:'|x|', desc:'负数翻正，正数不变', tags:['|x|','→ y'],
    subst:(s)=>`|${s}|`, domainText:'',
    eval:(x)=>({ok:true,y:Math.abs(x)}), process:(x,y)=>`|${fmt(x)}| = <em>${fmt(y)}</em>` },
  { id:'inv', name:'反比例', tex:'\\frac{1}{x}', short:'1/x', desc:'取倒数（x 不能是 0）', tags:['1/x','→ y'],
    subst:(s)=>`1/(${s})`, domainText:'x ≠ 0，0 不能做除数',
    eval:(x)=>x!==0?{ok:true,y:Math.round(1/x*100)/100}:{ok:false,reason:'x ≠ 0，0 不能做除数'},
    process:(x,y)=>`1 ÷ ${fmt(x)} = <em>${fmt(y)}</em>` },
  { id:'sqrt', name:'根式', tex:'\\sqrt{x}', short:'√x', desc:'开平方（负数不收）', tags:['√x','→ y'],
    subst:(s)=>`√(${s})`, domainText:'x ≥ 0，负数进不了根号机器',
    eval:(x)=>x>=0?{ok:true,y:Math.round(Math.sqrt(x)*100)/100}:{ok:false,reason:'x ≥ 0，负数进不了根号机器'},
    process:(x,y)=>`√${fmt(x)} = <em>${fmt(y)}</em>` },
  { id:'exp', name:'指数函数', tex:'2^{x}', short:'2ˣ', desc:'2 的 x 次方', tags:['2ˣ','→ y'],
    subst:(s)=>`2^(${s})`, domainText:'',
    eval:(x)=>{ const y=Math.pow(2,x); return isFinite(y)?{ok:true,y:Math.round(y*100)/100}:{ok:false,reason:'这个指数太大了，算不出来'}; },
    process:(x,y)=>`2<sup>${fmt(x)}</sup> = <em>${fmt(y)}</em>` },
  { id:'neg', name:'一次函数', tex:'-x+3', short:'−x+3', desc:'先取相反数，再加 3', tags:['−x+3','→ y'],
    subst:(s)=>`−(${s}) + 3`, domainText:'',
    eval:(x)=>({ok:true,y:-x+3}), process:(x,y)=>`−(${fmt(x)}) + 3 = <em>${fmt(y)}</em>` },
  { id:'sin', name:'三角函数', tex:'\\sin x', short:'sin x', desc:'正弦值（弧度制，保留 2 位）', tags:['sin x','→ y'],
    subst:(s)=>`sin(${s})`, domainText:'',
    eval:(x)=>({ok:true,y:Math.round(Math.sin(x)*100)/100}), process:(x,y)=>`sin(${fmt(x)}) = <em>${fmt(y)}</em>` },
  { id:'shift', name:'平移', tex:'x+1', short:'x+1', desc:'先加 1（默认给 g 机器）', tags:['x+1','→ g'],
    subst:(s)=>`(${s}) + 1`, domainText:'',
    eval:(x)=>({ok:true,y:x+1}), process:(x,y)=>`${fmt(x)} + 1 = <em>${fmt(y)}</em>` }
];

/* ---------------- 状态 ---------------- */
const S = {
  rule: RULES[0], gRule: RULES[9], composite: false, busy: false, modalOpen: false,
  time: 0, machineBoost: false, hover: null, drag: null, camDrag: null,
  raws: [], products: [], pickables: [], queue: [], hauling: false,
  beltSpeed: 2.6, slotValues: [-1, 0, 2, 3],
  domG: 'x', domRunning: false
};

/* ---------------- 补间引擎（墙钟时间，低帧率也不拖慢） ---------------- */
const tweens = [];
const ease = {
  linear: (t)=>t,
  outCubic: (t)=>1-Math.pow(1-t,3),
  inOutCubic: (t)=>t<.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2,
  outBack: (t)=>{ const c1=1.70158,c3=c1+1; return 1+c3*Math.pow(t-1,3)+c1*Math.pow(t-1,2); },
  outElastic: (t)=>{ const c4=2*Math.PI/3; return t===0?0:t===1?1:Math.pow(2,-10*t)*Math.sin((t*10-.75)*c4)+1; }
};
function tween(dur, update, done, easing) {
  return new Promise((resolve)=>{
    tweens.push({ start:0, dur:Math.max(.001,dur), update, easing:easing||ease.outCubic,
      done:()=>{ if(done) done(); resolve(); } });
  });
}
function updateTweens(now) {
  for (let i=tweens.length-1;i>=0;i--) {
    const w=tweens[i];
    if(!w.start) w.start=now;
    const k=Math.min(1,(now-w.start)/1000/w.dur), e=w.easing(k);
    w.update(e,k);
    if (k>=1) { tweens.splice(i,1); w.done(); }
  }
}
const wait = (s)=>tween(s,()=>{});
function moveTo(obj,target,speed,ez){
  const p0=obj.position.clone(), d=p0.distanceTo(target);
  return tween(Math.max(.16,d/speed), (e)=>obj.position.lerpVectors(p0,target,e), null, ez||ease.linear);
}
function scaleTo(obj,s,dur,ez){
  const s0=obj.scale.x;
  return tween(dur, (e)=>obj.scale.setScalar(s0+(s-s0)*e), null, ez||ease.outBack);
}

/* ---------------- 几何 / 贴图工具 ---------------- */
function roundedGeo(w,h,d,r){
  const s=new T.Shape(), x=-w/2, y=-h/2;
  s.moveTo(x+r,y); s.lineTo(x+w-r,y); s.quadraticCurveTo(x+w,y,x+w,y+r);
  s.lineTo(x+w,y+h-r); s.quadraticCurveTo(x+w,y+h,x+w-r,y+h);
  s.lineTo(x+r,y+h); s.quadraticCurveTo(x,y+h,x,y+h-r);
  s.lineTo(x,y+r); s.quadraticCurveTo(x,y,x+r,y);
  const b=Math.min(.055,r*.34);
  const g=new T.ExtrudeGeometry(s,{depth:d-2*b,bevelEnabled:true,bevelThickness:b,bevelSize:b,
    bevelSegments:2,curveSegments:6,steps:1});
  g.translate(0,0,-(d-2*b)/2); g.computeVertexNormals();
  return g;
}
function outline(target,color,opacity,threshold){
  const ls=new T.LineSegments(new T.EdgesGeometry(target.geometry,threshold||24),
    new T.LineBasicMaterial({color,transparent:true,opacity:opacity||.35}));
  target.add(ls);
  return ls;
}
function mat(color,o){ return new T.MeshStandardMaterial(Object.assign({color,roughness:.72,metalness:.04},o||{})); }
function mesh(geo,m,parent,pos,rot){
  const o=new T.Mesh(geo,m);
  if(pos) o.position.set(pos[0],pos[1],pos[2]);
  if(rot) o.rotation.set(rot[0],rot[1],rot[2]);
  if(parent) parent.add(o);
  o.castShadow=true; o.receiveShadow=true;
  return o;
}
/* 把一行文字切成「中文 / emoji / 数学变量 / 数学数字运算符」几段，
   分别用楷体与数学字体绘制 —— 所有数学字母数字都是标准高中数学排版。 */
function splitRuns(s){
  const out=[]; let cur=null;
  for(const ch of String(s)){
    let kind; const cp=ch.codePointAt(0);
    if(cp>0xFFFF || (cp>=0x2600&&cp<=0x27BF) || cp===0xFE0F) kind='emoji';
    else if(/[\u3400-\u9fff]/.test(ch)) kind='cn';
    else if(/[A-Za-z]/.test(ch)) kind='var';
    else kind='math';
    if(cur&&cur.kind===kind) cur.text+=ch;
    else { cur={kind,text:ch}; out.push(cur); }
  }
  return out;
}
function runFont(kind,size,weight){
  const base='"Cambria Math","STIX Two Math","Times New Roman",Georgia,serif';
  const wt=weight||'bold';
  if(kind==='cn')    return `${wt} ${size}px KaiTi, STKaiti, "楷体", "Microsoft YaHei", serif`;
  if(kind==='emoji') return `${size}px "Segoe UI Emoji","Apple Color Emoji","Noto Color Emoji",sans-serif`;
  if(kind==='var')   return `italic ${wt} ${size}px ${base}`;   // 变量斜体
  return `${wt} ${size}px ${base}`;                              // 数字 / 运算符正体
}
function mixedWidth(g,line,size,weight){
  let a=0;
  splitRuns(line).forEach(r=>{ g.font=runFont(r.kind,size,weight); a+=g.measureText(r.text).width; });
  return a;
}
function drawMixed(g,line,cx,cy,size,color,weight){
  const runs=splitRuns(line);
  runs.forEach(r=>{ g.font=runFont(r.kind,size,weight); r.w=g.measureText(r.text).width; });
  let x=cx-runs.reduce((a,r)=>a+r.w,0)/2;
  g.textAlign='left'; g.textBaseline='middle'; g.fillStyle=color;
  runs.forEach(r=>{ g.font=runFont(r.kind,size,weight); g.fillText(r.text,x,cy); x+=r.w; });
}
function labelTexture(text,o){
  o=o||{}; const w=o.w||512, h=o.h||256;
  const c=document.createElement('canvas'); c.width=w; c.height=h;
  const g=c.getContext('2d');
  if(o.bg){
    const r=o.radius||28; g.fillStyle=o.bg; g.beginPath();
    g.moveTo(r,0); g.lineTo(w-r,0); g.quadraticCurveTo(w,0,w,r);
    g.lineTo(w,h-r); g.quadraticCurveTo(w,h,w-r,h);
    g.lineTo(r,h); g.quadraticCurveTo(0,h,0,h-r);
    g.lineTo(0,r); g.quadraticCurveTo(0,0,r,0); g.closePath(); g.fill();
  }
  if(o.border){ g.lineWidth=o.borderWidth||7; g.strokeStyle=o.border; g.stroke(); }
  const fs0=o.size||112, color=o.color||'#22384e';
  const fontStr=(size)=>o.font||`${o.weight||'bold'} ${size}px KaiTi, STKaiti, "楷体", "Segoe UI Emoji", "Apple Color Emoji", sans-serif`;
  const lines=String(text).split('\n');
  const mixed=!!o.math && !o.font;
  let fs=fs0;
  if(!o.font){
    let guard=0;
    while(guard++<48){
      const maxW=Math.max.apply(null,lines.map(ln=>{
        if(mixed) return mixedWidth(g,ln,fs,o.weight);
        g.font=fontStr(fs); return g.measureText(ln).width;
      }));
      if(maxW<=w-38 || fs<=38) break;
      fs-=6;
    }
  }
  g.textBaseline='middle';
  const lh=fs*1.18;
  lines.forEach((ln,i)=>{
    const cy=h/2+(i-(lines.length-1)/2)*lh+(o.dy||0);
    if(mixed) drawMixed(g,ln,w/2,cy,fs,color,o.weight);
    else { g.font=fontStr(fs); g.textAlign='center'; g.fillStyle=color; g.fillText(ln,w/2,cy); }
  });
  const t=new T.CanvasTexture(c); t.encoding=T.sRGBEncoding; t.anisotropy=4;
  return t;
}
function labelPlane(text,w,h,o){
  const m=new T.MeshBasicMaterial({map:labelTexture(text,o),transparent:true,depthWrite:false,side:T.DoubleSide});
  return new T.Mesh(new T.PlaneGeometry(w,h),m);
}
function setLabel(plane,text,o){
  if(plane.material.map) plane.material.map.dispose();
  plane.material.map=labelTexture(text,o); plane.material.needsUpdate=true;
}
function beltTexture(){
  const c=document.createElement('canvas'); c.width=256; c.height=64;
  const g=c.getContext('2d');
  g.fillStyle='#bdd2dc'; g.fillRect(0,0,256,64);
  g.strokeStyle='rgba(48,78,98,.46)'; g.lineWidth=7;
  for(let i=-64;i<320;i+=32){ g.beginPath(); g.moveTo(i,0); g.lineTo(i+34,64); g.stroke(); }
  g.fillStyle='rgba(255,255,255,.6)'; g.fillRect(0,0,256,5);
  g.fillStyle='rgba(90,120,140,.12)'; g.fillRect(0,59,256,5);
  const t=new T.CanvasTexture(c);
  t.wrapS=t.wrapT=T.RepeatWrapping; t.repeat.set(22,1); t.encoding=T.sRGBEncoding;
  return t;
}
function woodTexture(){
  const c=document.createElement('canvas'); c.width=512; c.height=256;
  const g=c.getContext('2d');
  g.fillStyle='#d9b78b'; g.fillRect(0,0,512,256);
  for(let i=0;i<34;i++){
    g.strokeStyle=`rgba(120,80,42,${.05+Math.random()*.13})`; g.lineWidth=1+Math.random()*2.4;
    g.beginPath(); const y=Math.random()*256;
    g.moveTo(0,y); g.bezierCurveTo(170,y+Math.random()*12-6,340,y+Math.random()*12-6,512,y+Math.random()*8-4); g.stroke();
  }
  const t=new T.CanvasTexture(c); t.encoding=T.sRGBEncoding; return t;
}
function radialTexture(){
  const c=document.createElement('canvas'); c.width=256; c.height=256;
  const g=c.getContext('2d');
  const gr=g.createRadialGradient(128,128,10,128,128,128);
  gr.addColorStop(0,'rgba(255,255,255,1)'); gr.addColorStop(.45,'rgba(255,255,255,.55)');
  gr.addColorStop(1,'rgba(255,255,255,0)');
  g.fillStyle=gr; g.fillRect(0,0,256,256);
  return new T.CanvasTexture(c);
}
function glowTexture(){
  const c=document.createElement('canvas'); c.width=64; c.height=64;
  const g=c.getContext('2d');
  const gr=g.createRadialGradient(32,32,0,32,32,32);
  gr.addColorStop(0,'rgba(255,255,255,1)'); gr.addColorStop(.36,'rgba(255,255,255,.62)');
  gr.addColorStop(1,'rgba(255,255,255,0)');
  g.fillStyle=gr; g.fillRect(0,0,64,64);
  return new T.CanvasTexture(c);
}
const GLOW_TEX = glowTexture();

/* ---------------- 渲染器 / 场景 ---------------- */
const scene = new T.Scene();
const camera = new T.PerspectiveCamera(42, 1, .1, 140);
const renderer = new T.WebGLRenderer({antialias:true, alpha:true, powerPreference:'high-performance'});
renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
renderer.setSize(innerWidth,innerHeight);
renderer.setClearColor(0x000000,0);
renderer.outputEncoding = T.sRGBEncoding;
renderer.toneMapping = T.ACESFilmicToneMapping;
renderer.toneMappingExposure = 0.98;
renderer.shadowMap.enabled = true;
renderer.shadowMap.type = T.PCFSoftShadowMap;
$('#scene').appendChild(renderer.domElement);
const canvas = renderer.domElement;

scene.add(new T.AmbientLight(0xfff4e2,.48));
scene.add(new T.HemisphereLight(0xffffff,0xd8c39c,.34));
const sun = new T.DirectionalLight(0xfff7e9,1.00);
sun.position.set(7,13,9); sun.castShadow=true;
sun.shadow.mapSize.set(2048,2048);
sun.shadow.camera.left=-16; sun.shadow.camera.right=16;
sun.shadow.camera.top=12; sun.shadow.camera.bottom=-12;
sun.shadow.camera.near=1; sun.shadow.camera.far=46;
sun.shadow.bias=-.0006; sun.shadow.radius=3.5;
scene.add(sun);
const fillLight = new T.DirectionalLight(0xbcd9e8,.30);
fillLight.position.set(-9,6,-7); scene.add(fillLight);
const warmLight = new T.PointLight(0xffc078,0,12);
warmLight.position.set(0,2.8,2.6); scene.add(warmLight);

/* ---------------- 地面 / 光晕 ---------------- */
const ground = mesh(new T.PlaneGeometry(80,80), mat(0xe6d7bb,{roughness:1,transparent:true,opacity:.95}),
  scene, [0,-.02,0], [-Math.PI/2,0,0]);
ground.castShadow=false;
const halo = new T.Mesh(new T.PlaneGeometry(19,8),
  new T.MeshBasicMaterial({map:radialTexture(),color:0xb9a17c,transparent:true,opacity:.22,depthWrite:false}));
halo.rotation.x=-Math.PI/2; halo.position.set(0,.005,0); scene.add(halo);

/* ---------------- 传送带（带面与原料同向：从右往左） ---------------- */
let beltTex, beltTop;
const rollers=[], beltGroup=new T.Group(); scene.add(beltGroup);
function buildBelt(){
  beltTex=beltTexture();
  beltTop=mesh(new T.BoxGeometry(18.8,.16,2.1),
    new T.MeshStandardMaterial({map:beltTex,color:0xffffff,roughness:.86,metalness:.05}),
    beltGroup,[0,BELT.y,0]);
  beltTop.castShadow=false;
  outline(beltTop,0x3f6274,.30,30);
  for(const z of [-1.10,1.10]){
    mesh(new T.BoxGeometry(18.8,.24,.13), mat(0x7d9dab,{metalness:.4,roughness:.5}), beltGroup,[0,BELT.y+.03,z]);
  }
  for(const x of [BELT.minX,BELT.maxX]){
    const r=mesh(new T.CylinderGeometry(.44,.44,2.34,28), mat(0x6d90a3,{metalness:.42,roughness:.45}),
      beltGroup,[x,BELT.y-.06,0],[Math.PI/2,0,0]);
    rollers.push(r);
    for(const z of [-1.20,1.20])
      mesh(new T.CylinderGeometry(.15,.15,.07,20),mat(0xe9dcc1,{metalness:.3}),beltGroup,[x,BELT.y-.06,z],[Math.PI/2,0,0]);
  }
  for(let x=-8.4;x<=8.5;x+=1.4){
    rollers.push(mesh(new T.CylinderGeometry(.20,.20,.10,18),mat(0xc1d2da,{metalness:.32}),
      beltGroup,[x,BELT.y-.17,1.16],[Math.PI/2,0,0]));
    mesh(new T.CylinderGeometry(.075,.075,.12,14),mat(0x7d99a8,{metalness:.3}),
      beltGroup,[x,BELT.y-.17,1.23],[Math.PI/2,0,0]);
  }
  for(let x=-8;x<=8;x+=4){
    for(const z of [-.86,.86]){
      mesh(new T.CylinderGeometry(.072,.095,.60,10),mat(0x93a8b3,{metalness:.35}),beltGroup,[x,.29,z]);
      mesh(new T.CylinderGeometry(.22,.22,.06,16),mat(0x708996,{metalness:.3}),beltGroup,[x,.03,z]);
    }
  }
}
buildBelt();

const dropRing = new T.Mesh(new T.RingGeometry(.48,.60,44),
  new T.MeshBasicMaterial({color:0xdfa85a,transparent:true,opacity:0,side:T.DoubleSide,depthWrite:false}));
dropRing.rotation.x=-Math.PI/2; dropRing.position.set(0,BELT.top+.02,0); scene.add(dropRing);

/* ---------------- 加工机器 ---------------- */
function gear(radius,teeth,color){
  const g=new T.Group();
  mesh(new T.CylinderGeometry(radius,radius,.13,32),mat(color,{metalness:.5,roughness:.42}),g,[0,0,0],[Math.PI/2,0,0]);
  for(let i=0;i<teeth;i++){
    const a=i/teeth*Math.PI*2;
    const t=mesh(new T.BoxGeometry(.15,.21,.15),mat(color,{metalness:.5}),g,
      [Math.cos(a)*radius,Math.sin(a)*radius,0]);
    t.rotation.z=a;
  }
  mesh(new T.CylinderGeometry(radius*.35,radius*.35,.17,20),mat(0xecd9b4,{metalness:.35}),g,[0,0,.03],[Math.PI/2,0,0]);
  return g;
}
const MACHINES=[];
function buildMachine(letter,primary,startX,startScale){
  const group=new T.Group(); group.position.set(startX,0,0); group.scale.setScalar(startScale);
  const inner=new T.Group(); group.add(inner); scene.add(group);
  const bodyColor=primary?P.cream:P.cream2;
  const sideColor=primary?0x9fbfc7:0x9bcdbf;

  for(const x of [-1.30,1.30]) for(const z of [-.88,.88])
    mesh(roundedGeo(.42,.30,.42,.07),mat(0x2b4861,{metalness:.25}),inner,[x,.64,z]);

  const body=mesh(roundedGeo(3.50,3.40,2.50,.32),mat(bodyColor,{roughness:.68}),inner,[0,2.42,0]);
  outline(body,0x30455a,.42,26);
  for(const x of [-1.78,1.78])
    mesh(roundedGeo(.12,2.92,2.22,.10),mat(sideColor,{roughness:.6}),inner,[x,2.42,0]);

  const winFrame=mesh(roundedGeo(2.98,2.00,.16,.20),mat(0x2b4861,{metalness:.35,roughness:.5}),inner,[0,2.47,1.26]);
  outline(winFrame,0x16283a,.55,26);
  mesh(roundedGeo(2.78,1.80,.03,.16),mat(0x1b2f40,{roughness:.9}),inner,[0,2.47,1.35]);
  for(const x of [-1.36,1.36]) for(const y of [1.62,3.32])
    mesh(new T.CylinderGeometry(.065,.065,.05,12),mat(0xc9d6da,{metalness:.6}),inner,[x,y,1.34],[Math.PI/2,0,0]);

  const g1=gear(.46,12,0xd9a04a), g2=gear(.30,9,0x7db3a8);
  g1.position.set(-.72,2.66,1.43); g2.position.set(-.04,2.22,1.43); inner.add(g1,g2);
  mesh(new T.BoxGeometry(2.30,.10,.08),mat(0x6b8794,{metalness:.4}),inner,[0,1.78,1.42]);
  for(let i=0;i<5;i++)
    mesh(new T.CylinderGeometry(.10,.10,.09,14),mat(0xd8c49a,{metalness:.3}),inner,[-1.0+i*.5,1.78,1.46],[Math.PI/2,0,0]);

  const tagOpts={bg:'#f4e3bc',border:'rgba(120,88,40,.55)',color:'#573a17',size:132,w:512,h:256,radius:34,borderWidth:8,math:true};
  const tag1=labelPlane('2x+1',.98,.50,tagOpts), tag2=labelPlane('→ y',.98,.50,tagOpts);
  tag1.position.set(.92,2.70,1.44); tag2.position.set(.92,2.10,1.44); inner.add(tag1,tag2);

  const eyes=[];
  for(const x of [-.46,.46]){
    const e=new T.Group(); e.position.set(x,3.66,1.30); inner.add(e); eyes.push(e);
    mesh(new T.SphereGeometry(.205,20,16),mat(0xfffaf0,{roughness:.35}),e,[0,0,0]);
    mesh(new T.SphereGeometry(.098,16,12),mat(0x22313e,{roughness:.3}),e,[0,0,.16]);
    mesh(new T.SphereGeometry(.033,10,8),new T.MeshBasicMaterial({color:0xffffff}),e,[-.035,.045,.24]);
  }
  const smileCurve=new T.CatmullRomCurve3([
    new T.Vector3(-.30,3.34,1.32),new T.Vector3(0,3.20,1.34),new T.Vector3(.30,3.34,1.32)
  ]);
  mesh(new T.TubeGeometry(smileCurve,20,.032,8,false),mat(0x3a4b55),inner);

  const steam=[];
  for(const x of [-1.10,1.10]){
    mesh(new T.CylinderGeometry(.19,.19,.52,18),mat(0x9fb4bb,{metalness:.45}),inner,[x,4.35,-.15]);
    mesh(new T.TorusGeometry(.30,.18,10,20,Math.PI/2),mat(0x9fb4bb,{metalness:.45}),inner,[x,4.62,-.15],[0,0,Math.PI/2]);
    mesh(new T.CylinderGeometry(.30,.20,.24,18),mat(0x8099a4,{metalness:.45}),inner,[x+.30,4.62,-.15],[0,0,-Math.PI/2]);
    mesh(new T.TorusGeometry(.20,.055,8,20),mat(0xd98a55,{metalness:.3}),inner,[x,4.16,-.15],[Math.PI/2,0,0]);
    for(let i=0;i<7;i++){
      const sp=new T.Sprite(new T.SpriteMaterial({map:GLOW_TEX,color:0xfff6e8,transparent:true,
        opacity:0,depthWrite:false}));
      sp.scale.setScalar(.3); inner.add(sp);
      steam.push({sp,t:Math.random(),spd:.45+Math.random()*.4,bx:x+.30,by:4.78,bz:-.15,ph:i*1.7});
    }
  }
  for(const x of [-1.55,1.55]) for(const y of [1.25,3.55])
    mesh(new T.CylinderGeometry(.055,.055,.06,12),mat(0x8fa3ad,{metalness:.5}),inner,[x,y,1.27],[Math.PI/2,0,0]);
  mesh(new T.CylinderGeometry(.17,.17,.10,20),mat(0xd98a55,{metalness:.3}),inner,[1.30,1.12,1.30],[Math.PI/2,0,0]);
  mesh(new T.CylinderGeometry(.12,.12,.10,20),mat(0x8fc9bd,{metalness:.3}),inner,[1.62,1.12,1.30],[Math.PI/2,0,0]);

  const plate=labelPlane(primary?'函数机器':'预加工 g',1.62,.48,
    {bg:'#e9cfa2',border:'rgba(120,88,40,.5)',color:'#4a351c',size:104,w:512,h:256,radius:24,borderWidth:7,math:true});
  plate.position.set(0,1.03,1.30); inner.add(plate);

  const letterCard=labelPlane(letter,1.00,.66,
    {bg:'#fff8e8',border:'rgba(50,70,90,.45)',color:'#22374c',size:190,
     font:'italic bold 190px "Cambria Math", Georgia, serif',w:512,h:340,radius:44,borderWidth:9});
  letterCard.position.set(0,4.72,0); inner.add(letterCard);
  mesh(new T.BoxGeometry(.08,.36,.08),mat(0x8aa0ab),inner,[0,4.34,0]);

  const glows=[], doors=[];
  for(const s of [-1,1]){
    const door=mesh(roundedGeo(1.42,1.28,.08,.22),mat(0x1a2d3c,{roughness:.9}),inner,
      [s*1.83,1.52,0],[0,Math.PI/2,0]);
    doors.push(door);
    const gl=new T.Mesh(new T.PlaneGeometry(1.30,1.16),
      new T.MeshBasicMaterial({color:0x8fd8e8,transparent:true,opacity:0,blending:T.AdditiveBlending,
        side:T.DoubleSide,depthWrite:false}));
    gl.position.set(s*1.90,1.52,0); gl.rotation.y=Math.PI/2; inner.add(gl); glows.push(gl);
  }

  const M={
    group,inner,letter,primary,gears:[g1,g2],eyes,steam,tags:[tag1,tag2],glows,
    tagOpts,glow:0, blinkT:2+Math.random()*3, blink:0, shakeT:0,
    setTags(tags){ setLabel(tag1,tags[0]||letter,this.tagOpts); setLabel(tag2,tags[1]||'·',this.tagOpts); },
    pulse(){
      tween(.19,(e)=>inner.scale.setScalar(1+.065*e),null,ease.outCubic)
        .then(()=>tween(.44,(e)=>inner.scale.setScalar(1+.065*(1-e)),null,ease.outElastic));
    },
    doBlink(){ this.blink=1; },
    shake(){ this.shakeT=.55; },
    setGlow(v){ this._gt=v; },
    update(dt){
      const boost=S.machineBoost?2.7:1;
      this.gears[0].rotateZ(dt*1.05*boost);
      this.gears[1].rotateZ(-dt*1.55*boost);
      this.glow += (((this._gt)||0)-this.glow)*Math.min(1,dt*7);
      this.glows.forEach(g=>g.material.opacity=Math.max(0,this.glow*.62));
      warmLight.intensity=lerp(warmLight.intensity,S.machineBoost?1.5:0,Math.min(1,dt*5));
      this.blinkT-=dt;
      if(this.blinkT<=0){ this.blink=1; this.blinkT=3+Math.random()*3.5; }
      if(this.blink>0){
        this.blink=Math.max(0,this.blink-dt*5);
        const k=1-Math.sin((1-this.blink)*Math.PI)*.9;
        this.eyes.forEach(e=>e.scale.y=clamp(k,.12,1));
      } else this.eyes.forEach(e=>e.scale.y=lerp(e.scale.y,1,Math.min(1,dt*9)));
      if(this.shakeT>0){
        this.shakeT-=dt;
        inner.position.x=Math.sin(S.time*46)*.075*(this.shakeT/.55);
      } else inner.position.x=lerp(inner.position.x,0,Math.min(1,dt*8));
      this.steam.forEach(p=>{
        p.t+=dt*p.spd*(S.machineBoost?2.1:1);
        if(p.t>1) p.t=0;
        p.sp.position.set(p.bx+Math.sin(p.t*7+p.ph)*.13, p.by+p.t*1.25, p.bz);
        p.sp.material.opacity=(1-p.t)*(S.machineBoost?.48:.22);
        p.sp.scale.setScalar(.16+p.t*.52);
      });
    }
  };
  MACHINES.push(M);
  return M;
}
const FM = buildMachine('f',true,0,1);
const GM = buildMachine('g',false,3.75,0.001);
FM.setTags(S.rule.tags); GM.setTags(S.gRule.tags);

/* ---------------- 原料 / 产品木板（与带面相平、前移，不再挡住机器） ---------------- */
function buildTray(x,title,tint,wood){
  const g=new T.Group(); g.position.set(x,0,TRAY_Z); scene.add(g);
  const ring=new T.Mesh(new T.RingGeometry(1.92,2.30,52),
    new T.MeshBasicMaterial({color:tint,transparent:true,opacity:.20,side:T.DoubleSide,depthWrite:false}));
  ring.rotation.x=-Math.PI/2; ring.position.y=.03; g.add(ring);
  const trayTop=mesh(roundedGeo(3.94,.26,1.94,.14),new T.MeshStandardMaterial({map:woodTexture(),roughness:.9}),g,[0,.50,0]);
  outline(trayTop,0x7a5a34,.40,26);
  mesh(new T.BoxGeometry(3.98,.07,1.98),mat(tint,{roughness:.6,transparent:true,opacity:.5}),g,[0,.64,0]);
  for(const x2 of [-1.55,1.55]) for(const z of [-.72,.72])
    mesh(new T.CylinderGeometry(.085,.10,.42,10),mat(0x9d825c,{roughness:.9}),g,[x2,.23,z]);
  const sign=labelPlane(title,1.62,.52,{bg:'#fff7e7',border:'rgba(90,75,50,.42)',color:'#3c4d5e',
    size:120,w:512,h:256,radius:30,borderWidth:8,math:true});
  sign.position.set(0,1.52,-.70); g.add(sign);
  mesh(new T.BoxGeometry(.07,.72,.07),mat(0xb4a281),g,[0,1.05,-.70]);
  if(wood){
    const crate=new T.Group(); crate.position.set(0,.86,-1.55); crate.scale.setScalar(.68); g.add(crate);
    mesh(new T.CylinderGeometry(.05,.07,1.10,10),mat(0xb0a182),g,[0,.42,-1.55]);
    mesh(roundedGeo(1.20,.72,1.02,.07),new T.MeshStandardMaterial({map:woodTexture(),roughness:.92}),crate,[0,0,0]);
    for(const z of [-.55,.55]){
      const f=mesh(new T.BoxGeometry(1.20,.05,.48),mat(0xc9a16e,{roughness:.9}),crate,[0,.40,z]);
      f.rotation.x=z<0?.85:-.85;
    }
    for(const x2 of [-.60,.60]){
      const f=mesh(new T.BoxGeometry(.46,.05,1.02),mat(0xc9a16e,{roughness:.9}),crate,[x2,.40,0]);
      f.rotation.z=x2<0?-.85:.85;
    }
  }
  return g;
}
const trays=[buildTray(TRAY_X,'x 原料',0xdfa85a,true),buildTray(PROD_X,'y 产品',0x8fc9bd,false)];

/* ---------------- 原料 / 产品方块（标签支持表情与式子） ---------------- */
function makeBlock(value,kind){
  const isRaw=kind==='raw';
  const g=new T.Group();
  const body=mesh(roundedGeo(.74,.74,.74,.15),
    new T.MeshPhysicalMaterial({color:isRaw?0xe9b25e:0x63c2ab,roughness:.28,metalness:.06,
      clearcoat:.72,clearcoatRoughness:.24,transparent:true,opacity:.97,
      emissive:isRaw?0x6b3d12:0x124f42,emissiveIntensity:.14}),g);
  body.userData.owner=g;
  const edge=new T.LineSegments(new T.EdgesGeometry(new T.BoxGeometry(.765,.765,.765)),
    new T.LineBasicMaterial({color:isRaw?0x8a4d12:0x2c7a68,transparent:true,opacity:.72}));
  g.add(edge);
  const labOpts={bg:'rgba(255,252,242,.97)',border:'rgba(120,90,50,.34)',borderWidth:5,
    color:isRaw?'#6f3f10':'#125345',size:134,w:512,h:256,radius:26,math:true};
  const lp=labelPlane(wrapLabel(`${isRaw?'x':'y'} = ${fmt(value)}`,12),.72,.39,labOpts);
  lp.position.set(0,0,.388); g.add(lp);
  const haloSp=new T.Sprite(new T.SpriteMaterial({map:GLOW_TEX,color:isRaw?0xffce83:0x93efd6,
    transparent:true,opacity:.26,depthWrite:false,blending:T.AdditiveBlending}));
  haloSp.position.set(0,0,-.55);
  haloSp.scale.setScalar(1.30); g.add(haloSp);
  g.userData={type:kind,value,state:'idle',home:null,bob:Math.random()*6.28,vs:0,label:lp,
    labOpts,body,halo:haloSp,slot:-1};
  return g;
}
function rawHome(i){ return new T.Vector3(TRAY_X+SLOT_X[i]*TRAY_SCALE,BLOCK_Y,TRAY_Z); }
function productSlot(i){ return new T.Vector3(PROD_X+(-1.25+i*.62)*TRAY_SCALE,BLOCK_Y,TRAY_Z); }
function spawnRaw(value,slot){
  const b=makeBlock(value,'raw');
  const home=rawHome(slot);
  b.userData.home=home.clone(); b.userData.slot=slot;
  b.position.copy(home); b.position.y+=2.1;
  b.scale.setScalar(.15); b.userData.state='spawning';
  scene.add(b); S.raws.push(b); S.pickables.push(b.userData.body);
  tween(.72,(e)=>{ b.position.y=home.y+2.1*(1-e); },()=>{ b.userData.state='idle'; },ease.outCubic);
  scaleTo(b,1,.66,ease.outBack);
  return b;
}
S.slotValues.forEach((v,i)=>spawnRaw(v,i));
function refill(slot,value){
  if(S.raws.some(b=>b.userData.slot===slot && b.userData.state==='idle')) return;
  setTimeout(()=>{
    if(!S.raws.some(b=>b.userData.slot===slot && b.userData.state==='idle')) spawnRaw(value,slot);
  },1500);
}
function removeBlock(b){
  S.raws=S.raws.filter(x=>x!==b);
  S.pickables=S.pickables.filter(m=>m!==b.userData.body);
  scene.remove(b);
}
function setBlockLabel(o,text){ setLabel(o.userData.label,wrapLabel(text,12),o.userData.labOpts); }
function settleProduct(p){
  S.products.push(p);
  if(S.products.length>5){
    const old=S.products.shift();
    tween(.38,(e)=>old.scale.setScalar(1-e),()=>scene.remove(old),ease.outCubic);
  }
  S.products.forEach((q,i)=>moveTo(q,productSlot(i),7,ease.outBack));
  p.userData.state='product';
}
function burst(pos){
  for(let i=0;i<11;i++){
    const sp=new T.Sprite(new T.SpriteMaterial({map:GLOW_TEX,color:i%2?0xffd27a:0x9ff0d6,
      transparent:true,opacity:1,depthWrite:false,blending:T.AdditiveBlending}));
    sp.position.copy(pos); sp.scale.setScalar(.2); scene.add(sp);
    const a=Math.random()*Math.PI*2, r=.7+Math.random()*.9;
    const dx=Math.cos(a)*r, dy=.55+Math.random()*.85, dz=Math.sin(a)*r*.5;
    tween(.92,(e)=>{
      sp.position.set(pos.x+dx*e,pos.y+dy*e-.55*e*e,pos.z+dz*e);
      sp.material.opacity=1-e; sp.scale.setScalar(.2*(1-e*.45));
    },()=>{ scene.remove(sp); sp.material.dispose(); },ease.outCubic);
  }
}

/* ---------------- 数学工人（运走产品） ---------------- */
function buildWorker(){
  const g=new T.Group(); g.visible=false; scene.add(g);
  const cart=new T.Group(); g.add(cart);
  mesh(roundedGeo(1.55,.20,.95,.06),new T.MeshStandardMaterial({map:woodTexture(),roughness:.9}),cart,[0,.52,0]);
  for(const z of [-.46,.46]) mesh(new T.BoxGeometry(1.50,.34,.06),mat(0xc9a16e),cart,[0,.72,z]);
  for(const x of [-.62,.62]) mesh(new T.BoxGeometry(.06,.34,.95),mat(0xc9a16e),cart,[x,.72,0]);
  const wheels=[];
  for(const x of [-.62,.62]) for(const z of [-.44,.44]){
    wheels.push(mesh(new T.CylinderGeometry(.19,.19,.10,18),mat(0x4a6472,{metalness:.4}),cart,[x,.28,z],[Math.PI/2,0,0]));
  }
  const man=new T.Group(); man.position.set(-1.02,0,0); g.add(man);
  mesh(new T.CylinderGeometry(.26,.33,.72,16),mat(0x4f86a6),man,[0,1.02,0]);
  mesh(new T.SphereGeometry(.27,20,16),mat(0xf0cfae,{roughness:.8}),man,[0,1.58,0]);
  mesh(new T.CylinderGeometry(.31,.31,.10,20),mat(0x27425f),man,[0,1.82,0]);
  mesh(new T.CylinderGeometry(.20,.20,.22,20),mat(0x27425f),man,[0,1.94,0]);
  for(const x of [-.10,.10]) mesh(new T.SphereGeometry(.035,10,8),new T.MeshBasicMaterial({color:0x22313e}),man,[x,1.60,.25]);
  mesh(new T.CylinderGeometry(.07,.07,.50,12),mat(0xf0cfae),man,[.30,1.18,.06],[0,0,Math.PI/3]);
  const sign=labelPlane('∑ 数学工人',1.48,.46,{bg:'#fff7e7',border:'rgba(90,75,50,.5)',color:'#3c4d5e',size:96,w:512,h:256,radius:24,math:true});
  sign.position.set(0,1.52,.50); cart.add(sign);
  g.userData={wheels};
  return g;
}
const WORKER=buildWorker();
async function haulProducts(){
  if(S.hauling) return;
  if(!S.products.length){ showToast('产品台还是空的，先送一块原料进去加工吧'); return; }
  S.hauling=true;
  const w=WORKER, items=S.products.slice();
  const startX=PROD_X-4.6, stopX=PROD_X-1.15;
  w.position.set(startX,0,TRAY_Z+.30); w.visible=true; w.scale.setScalar(.85);
  await tween(.85,(e)=>{ w.position.x=lerp(startX,stopX,e); w.scale.setScalar(.85+.15*e); },null,ease.outCubic);
  for(let i=0;i<items.length;i++){
    const p=items[i];
    p.userData.state='hauling';
    const from=p.position.clone();
    const to=new T.Vector3(w.position.x+.30,1.12,w.position.z);
    await tween(.52,(e)=>{
      p.position.lerpVectors(from,to,e);
      p.position.y=lerp(from.y,to.y,e)+Math.sin(e*Math.PI)*.62;
      p.scale.setScalar(1-e*.78);
      p.rotation.y=e*Math.PI;
    },null,ease.inOutCubic);
    burst(p.position.clone());
    scene.remove(p);
    await wait(.06);
  }
  S.products=[];
  showToast(`数学工人推着小车运走 ${items.length} 件产品，产品台清空啦`);
  const endX=PROD_X-6.2;
  await tween(.9,(e)=>{ w.position.x=lerp(stopX,endX,e); },null,ease.inOutCubic);
  w.visible=false; w.scale.setScalar(.85); S.hauling=false;
}

/* ---------------- 动漫风动画背景（只放柔和形状，绝不放数学符号） ---------------- */
const decor=[];
function buildDecor(){
  // 1. 远处的卡通云：几片柔白圆片组成，缓慢横向漂移 + 上下轻浮
  for(let i=0;i<8;i++){
    const c=new T.Group();
    const n=3+Math.floor(Math.random()*2);
    for(let j=0;j<n;j++){
      const r=.52+Math.random()*.62;
      const m=new T.Mesh(new T.CircleGeometry(r,28),
        new T.MeshBasicMaterial({color:0xfffdf7,transparent:true,opacity:.30,depthWrite:false}));
      m.position.set((j-(n-1)/2)*.76, Math.sin(j*1.8)*.16, 0);
      c.add(m);
    }
    const s=.75+Math.random()*.85; c.scale.setScalar(s);
    c.position.set(-14+i*4.2, 5.4+Math.random()*3.2, -10-Math.random()*5);
    c.userData={kind:'cloud',base:c.position.y,bx:c.position.x,
      ph:Math.random()*6.28,sp:.16+Math.random()*.16};
    scene.add(c); decor.push(c);
  }
  // 2. 柔和 bokeh 光斑：呼吸 + 缓慢上浮
  for(let i=0;i<18;i++){
    const sp=new T.Sprite(new T.SpriteMaterial({map:GLOW_TEX,
      color:i%3===0?0xffd9a2:(i%3===1?0xbfe2da:0xfff3dc),
      transparent:true,opacity:.16,depthWrite:false,blending:T.AdditiveBlending}));
    const s0=.45+Math.random()*1.35;
    sp.position.set(-14+Math.random()*28, .8+Math.random()*7.4, -8-Math.random()*7);
    sp.scale.setScalar(s0);
    sp.userData={kind:'bokeh',base:sp.position.y,ph:Math.random()*6.28,
      sp:.28+Math.random()*.45,s0};
    scene.add(sp); decor.push(sp);
  }
  // 3. 远处圆润山丘 / 波浪色带：低饱和、视差微动
  const hillColors=[0xdbe8dd,0xe9dcc1,0xd7e4e7];
  for(let i=0;i<3;i++){
    const sh=new T.Shape(); sh.moveTo(-32,-3);
    for(let x=-32;x<=32;x+=1.5){
      sh.lineTo(x, .9+Math.sin(x*.21+i*1.7)*.72+Math.sin(x*.085+i)*.46);
    }
    sh.lineTo(32,-3); sh.closePath();
    const m=new T.Mesh(new T.ShapeGeometry(sh),
      new T.MeshBasicMaterial({color:hillColors[i],transparent:true,opacity:.26,
        depthWrite:false,side:T.DoubleSide}));
    m.position.set(0,0,-13.5-i*1.6);
    m.userData={kind:'hill',ph:i*1.9,sp:.10};
    scene.add(m); decor.push(m);
  }
  // 4. 飘落的花瓣 / 光点：旋转飘动，纯形状无任何文字符号
  for(let i=0;i<14;i++){
    const p=new T.Mesh(new T.CircleGeometry(.10+Math.random()*.06,5),
      new T.MeshBasicMaterial({color:i%2?0xf6d9b0:0xd3e9df,transparent:true,
        opacity:.46,side:T.DoubleSide,depthWrite:false}));
    p.position.set(-13+Math.random()*26,2+Math.random()*7.5,-6-Math.random()*7);
    p.userData={kind:'petal',base:p.position.y,bx:p.position.x,ph:Math.random()*6.28,
      sp:.32+Math.random()*.4,rot:(Math.random()-.5)*1.5};
    scene.add(p); decor.push(p);
  }
}
buildDecor();

/* ---------------- HUD / Toast ---------------- */
let hudTimer=null, toastTimer=null;
function showHud(html,kind){
  const h=$('#hud'), l=$('#hudLine');
  l.innerHTML=html; l.className='hud-line math'+(kind==='ok'?' ok':'');
  h.classList.add('show');
  clearTimeout(hudTimer);
  hudTimer=setTimeout(()=>h.classList.remove('show'),kind==='ok'?3600:1500);
}
function showToast(msg){
  const t=$('#toast'); t.innerHTML=msg; t.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer=setTimeout(()=>t.classList.remove('show'),3000);
}

/* ---------------- 加工流程 ---------------- */
function dropMinX(){
  const narrow=TRAY_SCALE<1;
  if(S.composite) return narrow?1.9:4.9;
  return narrow?1.6:4.0;
}
function isDropZone(p){ return p.x>dropMinX() && p.x<8.9 && Math.abs(p.z)<2.7; }
function enqueue(o){ S.queue.push(o); pump(); }
async function pump(){
  if(S.busy||!S.queue.length) return;
  S.busy=true;
  const o=S.queue.shift();
  try { await process(o); } catch(err){ console.error(err); showToast('加工过程出了点小状况，原料已送回'); }
  S.busy=false; pump();
}
async function process(o){
  const x0=o.userData.value;
  const symbolic=(typeof x0==='string');   // 表情 / 式子：当作整体代入
  const stages=S.composite
    ? [{m:GM,rule:S.gRule,label:'g'},{m:FM,rule:S.rule,label:'f'}]
    : [{m:FM,rule:S.rule,label:'f'}];
  let x=x0;

  for(let i=0;i<stages.length;i++){
    const st=stages[i];
    const cx=st.m.group.position.x;
    const doorX=cx+1.83*st.m.group.scale.x;
    const outX=cx-1.83*st.m.group.scale.x;
    await moveTo(o,new T.Vector3(doorX,RAW_TOP,0),S.beltSpeed,ease.linear);
    S.machineBoost=true; st.m.setGlow(1); st.m.pulse(); st.m.doBlink();
    showHud(symbolic
      ? `<i class="m">${st.label}</i>(${esc(x)}) 正在把「整体」代进式子…`
      : `<i class="m">${st.label}</i>(${fmt(x)}) 正在加工…`,'busy');
    await Promise.all([
      moveTo(o,new T.Vector3(cx,1.55,0),4.2,ease.inOutCubic),
      scaleTo(o,.02,.44,ease.outCubic)
    ]);

    let y, expr;
    if(symbolic){
      await wait(.60);
      y=st.rule.subst(x);
      expr=`<em>${esc(y)}</em>`;
      showHud(`<i class="m">${st.label}</i>(${esc(x)}) = ${expr}`,'ok');
    }else{
      const ev=st.rule.eval(x);
      if(!ev.ok){
        st.m.shake(); st.m.setGlow(0); S.machineBoost=false;
        showToast(`⚠️ <span class="math"><i class="m">x</i> = ${fmt(x)}</span> 不能进「${st.rule.name}」：${esc(ev.reason||st.rule.domainText)}`);
        o.position.set(cx,1.55,0); o.scale.setScalar(.02);
        await scaleTo(o,1,.5,ease.outBack);
        showHud(`<i class="m">${st.label}</i>(${fmt(x)}) 无定义 → 原料退回`,'busy');
        await moveTo(o,o.userData.home,9,ease.inOutCubic);
        o.userData.state='idle'; o.userData.value=x0;
        setBlockLabel(o,`x = ${fmt(x0)}`);
        return;
      }
      await wait(.72);
      y=ev.y; expr=st.rule.process(x,y);
      showHud(`<i class="m">${st.label}</i>(${fmt(x)}) = ${expr}`,'ok');
    }
    st.m.setGlow(0);

    if(i<stages.length-1){
      o.position.set(outX,RAW_TOP,0); o.scale.setScalar(.02);
      await scaleTo(o,1,.55,ease.outBack);
      x=y; o.userData.value=y;
      setBlockLabel(o,`g = ${fmt(y)}`);
    }else{
      const p=makeBlock(y,'product');
      p.position.set(outX,RAW_TOP,0); p.scale.setScalar(.02);
      scene.add(p); burst(p.position.clone());
      removeBlock(o);
      S.machineBoost=false;
      await scaleTo(p,1,.62,ease.outBack);
      // 先沿带面平滑左行，再斜着挪到旁边木板（一个小跳弧，不突兀）
      const laneX=outX-0.9;
      await moveTo(p,new T.Vector3(laneX,RAW_TOP,0),S.beltSpeed,ease.linear);
      const dest=productSlot(Math.min(S.products.length,4)), from=p.position.clone();
      await tween(.86,(e)=>{
        p.position.lerpVectors(from,dest,e);
        p.position.y=lerp(from.y,dest.y,e)+Math.sin(e*Math.PI)*.38;
        p.rotation.y=e*Math.PI*.35;
      },null,ease.inOutCubic);
      settleProduct(p);
      const label=symbolic
        ? (S.composite?`<i class="m">f</i>(<i class="m">g</i>(${esc(x0)})) = <em>${esc(y)}</em>`
                      :`<i class="m">f</i>(${esc(x0)}) = <em>${esc(y)}</em>`)
        : (S.composite?`<i class="m">f</i>(<i class="m">g</i>(${fmt(x0)})) = ${expr}`
                      :`<i class="m">${st.label}</i>(${fmt(x)}) = ${expr}`);
      showHud(label,'ok');
    }
  }
  S.machineBoost=false;
}

/* ---------------- MathJax 排版 ---------------- */
function typeset(roots){
  const mj=window.MathJax;
  if(!mj||!mj.startup||!mj.startup.promise||!mj.typesetPromise) return;
  mj.startup.promise.then(()=>{
    const els=[];
    (roots||[document.body]).forEach(root=>{
      if(!root) return;
      if(root.classList&&root.classList.contains('mj')) els.push(root);
      if(root.querySelectorAll) root.querySelectorAll('.mj[data-tex]').forEach(e=>els.push(e));
    });
    const todo=[];
    els.forEach(el=>{
      const tex=el.getAttribute('data-tex');
      if(!tex||el.dataset.rendered===tex) return;
      el.textContent='\\('+tex+'\\)';
      el.dataset.rendered=tex;
      todo.push(el);
    });
    if(todo.length) return mj.typesetPromise(todo);
  }).catch(()=>{});
}

/* ---------------- 规则 UI ---------------- */
function renderRuleList(){
  const list=$('#ruleList'); list.innerHTML='';
  RULES.forEach((r,i)=>{
    const d=document.createElement('div');
    d.className='rule-card'+(i===0?' active':'');
    d.innerHTML=`<span class="rc-tex math"><span class="mj" data-tex="${escAttr('f(x)='+r.tex)}"><i class="m">f</i>(<i class="m">x</i>) = ${esc(r.short)}</span></span><span class="rc-name">${r.name}</span>`;
    d.addEventListener('click',()=>selectRule(i));
    list.appendChild(d);
  });
  const c=document.createElement('div');
  c.className='rule-card custom-card';
  c.innerHTML='✎ 自定义（在下面写式子装到机器）';
  c.addEventListener('click',()=>{ $('#exprInput').focus(); $('#exprInput').select(); });
  list.appendChild(c);
  typeset([list]);
}
function setCurrentRuleView(r){
  $('#currentRule').innerHTML=`<span class="mj" data-tex="${escAttr('f(x)='+r.tex)}"><i class="m">f</i>(<i class="m">x</i>) = ${esc(r.short)}</span>`;
  $('#currentDesc').textContent=r.desc;
  typeset([$('#currentRule')]);
}
function selectRule(i){
  S.rule=RULES[i];
  setCurrentRuleView(S.rule);
  document.querySelectorAll('.rule-card').forEach((el,k)=>el.classList.toggle('active',k===i));
  const cur=$('.rule-current'); cur.classList.add('bump');
  setTimeout(()=>cur.classList.remove('bump'),340);
  FM.setTags(S.rule.tags); FM.pulse(); FM.doBlink();
  showToast(`加工规则换成「${S.rule.name}」`);
}
renderRuleList();

function gRuleNameHTML(r){
  return `<span class="mj" data-tex="${escAttr(r.tex)}">${esc(r.short)}</span>`;
}
function renderGRow(){
  const row=$('#gRuleRow'); row.innerHTML='';
  RULES.forEach((r)=>{
    const b=document.createElement('button');
    b.type='button'; b.className='g-chip'+(S.gRule===r?' active':'');
    b.innerHTML=gRuleNameHTML(r);
    b.addEventListener('click',()=>{
      S.gRule=r; GM.setTags([r.short,'→ g']); GM.pulse(); GM.doBlink();
      $('#gRuleName').innerHTML=gRuleNameHTML(r);
      renderGRow();
      showToast(`预加工 <span class="math"><i class="m">g</i></span> 换成 <span class="math">${esc(r.short)}</span>`);
    });
    row.appendChild(b);
  });
  typeset([row]);
}
renderGRow();

function previewExpr(){
  const src=$('#exprInput').value;
  const pv=$('#exprPreview');
  try{
    const r=buildCustomRule(src);
    pv.innerHTML=`<span class="mj" data-tex="${escAttr('f(x)='+r.tex)}"><i class="m">f</i>(<i class="m">x</i>) = ${esc(r.short)}</span>`;
    $('#exprHint').textContent=r.domainText?('定义域要注意：'+r.domainText):'可用 + − × ÷ ^、x²、√、|x|、sin cos tan ln log、π';
    $('#exprHint').style.color='';
  }catch(e){
    pv.innerHTML=`<span style="color:#a3541f;font-size:15px">${esc(e.message)}</span>`;
    $('#exprHint').textContent='改一改，例如 2x+1、x^2、√(x)、1/x、2^x';
    $('#exprHint').style.color='#a3541f';
  }
  typeset([pv]);
}
function applyCustom(which){
  let r;
  try{ r=buildCustomRule($('#exprInput').value,which==='g'?'自定义 g':'自定义 f'); }
  catch(e){ showToast('式子看不懂：'+esc(e.message)); return; }
  if(which==='f'){
    S.rule=r; setCurrentRuleView(r);
    document.querySelectorAll('.rule-card').forEach(el=>el.classList.remove('active'));
    FM.setTags(r.tags); FM.pulse(); FM.doBlink();
    showToast(`已把 <span class="math">${esc(r.short)}</span> 装到 <span class="math"><i class="m">f</i></span> 机器`);
  }else{
    S.gRule=r; GM.setTags([r.short,'→ g']); GM.pulse(); GM.doBlink();
    $('#gRuleName').innerHTML=gRuleNameHTML(r); typeset([$('#gRuleBox')]); renderGRow();
    showToast(`已把 <span class="math">${esc(r.short)}</span> 装到 <span class="math"><i class="m">g</i></span> 机器`);
  }
}

/* ---------------- 复合模式 / 布局 ---------------- */
function placeMachines(animate){
  const narrow=innerWidth/innerHeight<.8, on=S.composite;
  const gx=on?(narrow?2.20:3.20):3.20;
  const fx=on?-1.50:0;
  const gs=on?.84:0.001, fs=on?.84:1;
  GM.group.position.x=gx;
  if(animate){
    const fx0=FM.group.position.x, fs0=FM.group.scale.x, gs0=GM.group.scale.x;
    tween(.62,(e)=>{
      FM.group.position.x=lerp(fx0,fx,e);
      FM.group.scale.setScalar(lerp(fs0,fs,e));
      GM.group.scale.setScalar(lerp(gs0,gs,e));
    },null,ease.outBack);
    FM.pulse(); if(on) GM.pulse();
  }else{
    FM.group.position.x=fx; FM.group.scale.setScalar(fs); GM.group.scale.setScalar(gs);
  }
}
function layoutForMode(){
  const a=innerWidth/innerHeight, narrow=a<.8, on=S.composite;
  TRAY_X = narrow ? (on?3.20:2.70) : (on?5.30:4.90);
  PROD_X = narrow ? (on?-3.00:-2.40) : (on?-3.70:-3.00);
  TRAY_Z = narrow ? 2.75 : 3.15;
  TRAY_SCALE = narrow ? .72 : 1;
  trays[0].position.set(TRAY_X,0,TRAY_Z); trays[1].position.set(PROD_X,0,TRAY_Z);
  trays.forEach(t=>t.scale.set(TRAY_SCALE,1,TRAY_SCALE));
  S.raws.forEach(o=>{
    if(o.userData.state==='idle'){
      o.userData.home.copy(rawHome(o.userData.slot));
      o.position.copy(o.userData.home);
    }
  });
  S.products.forEach((p,i)=>{ if(p.userData.state==='product') p.position.copy(productSlot(i)); });
  baseDist = narrow ? (on?29:26) : (on?18.2:(a<1.1?22:a<1.5?18.6:17.5));
  camera.fov = narrow?50:42;
  tDist = baseDist;
}
function setComposite(on){
  S.composite=on;
  $('#gRuleBox').hidden=!on;
  $('#applyGBtn').hidden=!on;
  placeMachines(true);
  layoutForMode();
  camera.updateProjectionMatrix();
  showToast(on?'复合加工开启：先过 g 机器，再过 ƒ 机器（g 规则可自己选）':'已切回单台机器');
}

/* ---------------- 相机 ---------------- */
const target=new T.Vector3(0,1.30,0);
let tYaw=0,tPitch=.36,tDist=17.5,cYaw=0,cPitch=.36,cDist=17.5,baseDist=17.5,cameraReady=false;
function updateCamera(){
  cYaw=lerp(cYaw,tYaw,.09); cPitch=lerp(cPitch,tPitch,.09); cDist=lerp(cDist,tDist,.09);
  const cp=Math.cos(cPitch);
  camera.position.set(target.x+cDist*cp*Math.sin(cYaw),
    target.y+cDist*Math.sin(cPitch), target.z+cDist*cp*Math.cos(cYaw));
  camera.lookAt(target);
}
function setPanel(collapsed,user){
  const pe=$('#rulePanel');
  pe.classList.toggle('collapsed',collapsed);
  document.body.classList.toggle('panel-closed',collapsed);
  $('#panelToggle').textContent=collapsed?'展开规则 ▾':'收起 ◂';
  if(user) pe.dataset.touched='1';
}
function resize(){
  const w=innerWidth,h=innerHeight;
  const pe=$('#rulePanel');
  const narrow=w/h<.8;
  if(!pe.dataset.touched) setPanel(narrow,false);
  layoutForMode();
  placeMachines(false);
  camera.aspect=w/h; camera.updateProjectionMatrix();
  renderer.setSize(w,h);
  renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
  if(!cameraReady){ cYaw=tYaw; cPitch=tPitch; cDist=tDist; cameraReady=true; }
}
window.addEventListener('resize',resize); resize();

/* ---------------- 指针交互 ---------------- */
const ray=new T.Raycaster(), ndc=new T.Vector2();
const dragPlane=new T.Plane(new T.Vector3(0,1,0),-RAW_Y);
function setNDC(e){
  const r=canvas.getBoundingClientRect();
  ndc.set(((e.clientX-r.left)/r.width)*2-1, -((e.clientY-r.top)/r.height)*2+1);
}
function hitRaw(){
  ray.setFromCamera(ndc,camera);
  const hits=ray.intersectObjects(S.pickables,false);
  for(const h of hits){
    const o=h.object.userData.owner;
    if(o && o.userData.state==='idle') return o;
  }
  return null;
}
canvas.addEventListener('pointerdown',(e)=>{
  if(S.modalOpen) return;
  setNDC(e);
  const o=hitRaw();
  try{ canvas.setPointerCapture(e.pointerId); }catch(_){}
  if(o){
    o.userData.state='dragging';
    const p=new T.Vector3(); ray.ray.intersectPlane(dragPlane,p);
    S.drag={obj:o,offset:new T.Vector3().subVectors(o.position,p),id:e.pointerId};
    S.hover=o;
    canvas.classList.add('grabbing');
  }else{
    S.camDrag={x:e.clientX,y:e.clientY,yaw:tYaw,pitch:tPitch,id:e.pointerId};
    canvas.classList.add('grabbing');
  }
});
canvas.addEventListener('pointermove',(e)=>{
  setNDC(e);
  if(S.drag){
    ray.setFromCamera(ndc,camera);
    const p=new T.Vector3();
    if(ray.ray.intersectPlane(dragPlane,p)){
      const o=S.drag.obj;
      o.position.copy(p).add(S.drag.offset);
      o.position.y=RAW_Y+.10;
      o.rotation.y=lerp(o.rotation.y,Math.sin(S.time*2)*.22,.12);
      const ok=isDropZone(o.position);
      beltTop.material.emissive.setHex(ok?0x4a3410:0x000000);
      beltTop.material.emissiveIntensity=ok?.20:0;
      dropRing.position.x=clamp(o.position.x,dropMinX(),8.7);
      dropRing.material.opacity=lerp(dropRing.material.opacity,ok?.85:0,.16);
    }
  }else if(S.camDrag){
    tYaw=S.camDrag.yaw+(e.clientX-S.camDrag.x)*.005;
    tPitch=clamp(S.camDrag.pitch+(e.clientY-S.camDrag.y)*.003,.08,.90);
  }else{
    S.hover=hitRaw();
    canvas.classList.toggle('over-raw',!!S.hover);
  }
});
async function endPointer(e){
  setNDC(e);
  if(S.drag){
    const o=S.drag.obj; S.drag=null;
    canvas.classList.remove('grabbing');
    beltTop.material.emissive.setHex(0x000000); beltTop.material.emissiveIntensity=0;
    dropRing.material.opacity=0;
    if(isDropZone(o.position)){
      o.userData.state='belt';
      const drop=new T.Vector3(clamp(o.position.x,dropMinX()+.1,8.7),RAW_TOP,0);
      await moveTo(o,drop,7,ease.outCubic);
      scaleTo(o,1,.32,ease.outBack);
      showToast(`原料 <span class="math"><i class="m">x</i> = ${esc(fmt(o.userData.value))}</span> 已上带，开始加工`);
      enqueue(o);
      refill(o.userData.slot,o.userData.value);
    }else{
      const home=o.userData.home;
      await moveTo(o,home,8,ease.inOutCubic);
      o.userData.state='idle';
    }
  }else if(S.camDrag){
    S.camDrag=null; canvas.classList.remove('grabbing');
  }
}
canvas.addEventListener('pointerup',endPointer);
canvas.addEventListener('pointercancel',endPointer);
canvas.addEventListener('wheel',(e)=>{
  e.preventDefault();
  tDist=clamp(tDist+e.deltaY*.012,9,38);
},{passive:false});
canvas.addEventListener('dblclick',()=>{ tYaw=0; tPitch=.36; tDist=baseDist; });

/* ---------------- 通用 iPhone 式缩放模块 ---------------- */
function createZoom(layerSel,cardSel,btnSel){
  const layer=$(layerSel), card=$(cardSel), btn=$(btnSel);
  let open=false;
  function set(tx,ty,s,o){
    card.style.setProperty('--tx',tx+'px'); card.style.setProperty('--ty',ty+'px');
    card.style.setProperty('--s',String(s)); card.style.setProperty('--o',String(o));
  }
  function origin(){
    card.classList.add('no-anim'); set(0,0,1,1);
    void card.offsetWidth;
    const b=btn.getBoundingClientRect(), c=card.getBoundingClientRect();
    return {dx:(b.left+b.width/2)-(c.left+c.width/2), dy:(b.top+b.height/2)-(c.top+c.height/2)};
  }
  return {
    get isOpen(){ return open; },
    show(){
      if(open) return;
      open=true; S.modalOpen=true;
      const off=origin(); set(off.dx,off.dy,.07,0);
      layer.classList.remove('closing');
      layer.classList.add('show'); layer.setAttribute('aria-hidden','false');
      void card.offsetWidth;
      card.classList.remove('no-anim'); void card.offsetWidth;
      set(0,0,1,1);
      typeset([card]);
    },
    hide(){
      if(!open) return;
      open=false;
      const off=origin();
      layer.classList.add('closing');
      void card.offsetWidth;
      card.classList.remove('no-anim'); void card.offsetWidth;
      set(off.dx,off.dy,.07,0);
      setTimeout(()=>{
        card.style.setProperty('--o','0');
        layer.classList.remove('show'); layer.classList.remove('closing');
        layer.setAttribute('aria-hidden','true'); S.modalOpen=false;
      },700);
    }
  };
}
const conceptZoom=createZoom('#conceptLayer','#conceptCard','#conceptBtn');
const domainZoom =createZoom('#domainLayer','#domainCard','#domainBtn');

/* ---------------- 抽象函数定义域模块：动画舞台 ---------------- */
const DOM_AX_LO=-3, DOM_AX_HI=7;
const DOM_XS=[-2,-1,-0.5,0,0.5,1,1.5,2,3,4,5];
const DOM_G={
  x:     {tex:'x',         short:'x',    f:(x)=>x,            ok:()=>true},
  linear:{tex:'2x+1',      short:'2x+1',f:(x)=>2*x+1,        ok:()=>true},
  shift: {tex:'x-1',       short:'x−1', f:(x)=>x-1,          ok:()=>true},
  square:{tex:'x^{2}',     short:'x²',  f:(x)=>x*x,          ok:()=>true},
  sqrt:  {tex:'\\sqrt{x}', short:'√x',  f:(x)=>Math.sqrt(x), ok:(x)=>x>=0}
};
const domPct=(v)=>clamp((v-DOM_AX_LO)/(DOM_AX_HI-DOM_AX_LO)*100,0,100);
function scanIntervals(test,lo,hi){
  const step=.02, pts=[]; let inSeg=false, start=lo;
  for(let x=lo;x<=hi+1e-9;x+=step){
    let ok=false;
    try{ ok=test(x); }catch(_){}
    if(ok&&!inSeg){ inSeg=true; start=x; }
    if(!ok&&inSeg){ inSeg=false; pts.push([start,x-step]); }
  }
  if(inSeg) pts.push([start,hi]);
  return pts.map(([l,r])=>[Math.round(l*100)/100,Math.round(r*100)/100]).filter(([l,r])=>r>=l);
}
function intervalsTex(pts){
  if(!pts.length) return '\\varnothing';
  return pts.map(([l,r])=>{
    const L=l<=-19.98?'-\\infty':fmt(l);
    const R=r>=19.98?'+\\infty':fmt(r);
    return (L==='-\\infty'?'(':'[')+L+', '+R+(R==='+\\infty'?')':']');
  }).join('\\cup');
}
function domParams(){
  let a=parseFloat($('#domA').value), b=parseFloat($('#domB').value);
  if(!isFinite(a)) a=0;
  if(!isFinite(b)) b=4;
  if(a>b){ const t=a; a=b; b=t; $('#domA').value=a; $('#domB').value=b; }
  return {a,b};
}
function initDomTicks(){
  document.querySelectorAll('.dm-ticks').forEach(bar=>{
    bar.querySelectorAll('span').forEach(sp=>{ sp.style.left=domPct(parseFloat(sp.dataset.v))+'%'; });
  });
}
function domSolvable(g,a,b){
  return scanIntervals((x)=>{
    if(!g.ok(x)) return false;
    let v; try{ v=g.f(x); }catch(_){ return false; }
    return isFinite(v)&&v>=a-1e-9&&v<=b+1e-9;
  },-20,20);
}
async function runDomainLab(){
  if(S.domRunning) return;
  S.domRunning=true;
  const g=DOM_G[S.domG]||DOM_G.x, {a,b}=domParams();
  const inner=$('#dmInner'), cells=$('#dmCells'), bandF=$('#dmBandFixed'),
        bandX=$('#dmBandX'), ans=$('#dmAnswer'), solve=$('#dmSolve'), tag=$('#dmFixedTag');
  initDomTicks();

  // ① 括号里的内容换成 g(x)：Q 弹淡入，数学格式
  inner.classList.remove('flip'); void inner.offsetWidth;
  inner.innerHTML=`<span class="mj" data-tex="${escAttr(g.tex)}">${esc(g.short)}</span>`;
  typeset([inner]);
  inner.classList.add('flip');

  // ② 上行「括号整体 ∈ [a,b]」固定不动，脉动强调「同一个范围」
  bandF.style.left=domPct(a)+'%';
  bandF.style.width=Math.max(.5,domPct(b)-domPct(a))+'%';
  tag.classList.remove('pulse'); void tag.offsetWidth; tag.classList.add('pulse');

  // ③ 中间不等式：解 a ≤ g(x) ≤ b
  const solveTex=fmt(a)+'\\le '+g.tex+'\\le '+fmt(b);
  solve.innerHTML=`<span class="dm-down">⇓</span><span class="mj" data-tex="${escAttr(solveTex)}">${esc(fmt(a)+' ≤ '+g.short+' ≤ '+fmt(b))}</span><span class="dm-down">⇓</span>`;
  typeset([solve]);
  solve.classList.remove('show'); void solve.offsetWidth; solve.classList.add('show');

  // ④ 下行：候选 x 逐个过闸门，落在整体范围里的亮绿灯
  cells.innerHTML='';
  ans.classList.remove('show');
  bandX.style.left=domPct(a)+'%';
  bandX.style.width=Math.max(.5,domPct(b)-domPct(a))+'%';
  const nodes=DOM_XS.map((x)=>{
    const d=document.createElement('div'); d.className='dm-cell2';
    d.innerHTML=`<span class="mj" data-tex="x=${escAttr(fmt(x))}">x = ${esc(fmt(x))}</span>`;
    cells.appendChild(d); return d;
  });
  typeset([cells]);
  for(let i=0;i<DOM_XS.length;i++){
    const x=DOM_XS[i], n=nodes[i];
    let v=NaN, pass=false;
    try{ v=g.f(x); }catch(_){}
    pass=g.ok(x)&&isFinite(v)&&v>=a-1e-9&&v<=b+1e-9;
    n.classList.add('in');
    await new Promise(r=>setTimeout(r,92));
    n.classList.add(pass?'pass':'reject');
  }
  await new Promise(r=>setTimeout(r,240));

  // ⑤ x 的范围条滑到解区间 + 答案淡入
  const pts=domSolvable(g,a,b), tex=intervalsTex(pts);
  if(pts.length){
    const [l,r]=pts[0];
    bandX.style.left=domPct(l)+'%';
    bandX.style.width=Math.max(1,domPct(r)-domPct(l))+'%';
  }else bandX.style.width='0%';
  ans.innerHTML=`<span class="mj" data-tex="x\\in ${escAttr(tex)}">x ∈ ${esc(tex)}</span>`;
  typeset([ans]);
  ans.classList.add('show');
  S.domRunning=false;
}

/* ---------------- 按钮绑定 ---------------- */
$('#conceptBtn').addEventListener('click',()=>{ domainZoom.hide(); conceptZoom.show(); });
$('#closeConcept').addEventListener('click',()=>conceptZoom.hide());
$('#backBtn').addEventListener('click',()=>conceptZoom.hide());
$('#conceptMask').addEventListener('click',()=>conceptZoom.hide());
$('#domainBtn').addEventListener('click',()=>{ conceptZoom.hide(); domainZoom.show(); setTimeout(runDomainLab,720); });
$('#closeDomain').addEventListener('click',()=>domainZoom.hide());
$('#backDomain').addEventListener('click',()=>domainZoom.hide());
$('#domainMask').addEventListener('click',()=>domainZoom.hide());
window.addEventListener('keydown',(e)=>{
  if(e.key==='Escape'){ conceptZoom.hide(); domainZoom.hide(); }
});
$('#resetBtn').addEventListener('click',()=>{ tYaw=0; tPitch=.36; tDist=baseDist; showToast('视角已复位'); });
$('#haulBtn').addEventListener('click',haulProducts);
$('#panelToggle').addEventListener('click',()=>{
  const pe=$('#rulePanel');
  setPanel(!pe.classList.contains('collapsed'),true);
});
$('#panelHandle').addEventListener('click',()=>setPanel(false,true));
$('#compositeToggle').addEventListener('change',(e)=>setComposite(e.target.checked));
$('#exprInput').addEventListener('input',previewExpr);
$('#exprInput').addEventListener('keydown',(e)=>{ if(e.key==='Enter') applyCustom('f'); });
$('#applyFBtn').addEventListener('click',()=>applyCustom('f'));
$('#applyGBtn').addEventListener('click',()=>applyCustom('g'));
$('#spawnBtn').addEventListener('click',()=>{
  const raw=$('#xInput').value.trim();
  if(!raw){ showToast('写点什么当原料吧：数字、表情或式子都行'); return; }
  const value=isNumericRaw(raw)?Number(raw):raw;
  let slot=0;
  const taken=S.raws.filter(b=>b.userData.state==='idle').map(b=>b.userData.slot);
  for(let i=0;i<SLOT_X.length;i++) if(!taken.includes(i)){ slot=i; break; }
  const olds=S.raws.filter(b=>b.userData.slot===slot);
  olds.forEach(b=>{ b.userData.state='removing'; tween(.35,(e)=>b.scale.setScalar(1-e),()=>removeBlock(b),ease.outCubic); });
  S.slotValues[slot]=value;
  setTimeout(()=>spawnRaw(value,slot),220);
  showToast(`新原料 <span class="math"><i class="m">x</i> = ${esc(fmt(value))}</span> 已放到料架（整体看待）`);
});
$('#xInput').addEventListener('keydown',(e)=>{ if(e.key==='Enter') $('#spawnBtn').click(); });
$('#domRun').addEventListener('click',runDomainLab);
document.querySelectorAll('.dm-chip').forEach(b=>b.addEventListener('click',()=>{
  document.querySelectorAll('.dm-chip').forEach(c=>c.classList.remove('active'));
  b.classList.add('active');
  S.domG=b.dataset.g;
  runDomainLab();
}));
['#domA','#domB'].forEach(s=>$(s).addEventListener('change',runDomainLab));

/* ---------------- MathJax 初始排版 ---------------- */
function waitMathJax(){
  const mj=window.MathJax;
  if(mj&&mj.startup&&mj.startup.promise&&mj.typesetPromise){
    mj.startup.promise.then(()=>{
      typeset([$('#rulePanel'),$('#exprPreview'),$('#conceptCard')]);
    }).catch(()=>{});
  }else setTimeout(waitMathJax,120);
}
waitMathJax();
previewExpr();

/* ---------------- 主循环 ---------------- */
let last=performance.now(), lastTweenNow=last;
function animate(now){
  requestAnimationFrame(animate);
  lastTweenNow=now;
  const dt=Math.min(.10,(now-last)/1000); last=now; S.time+=dt;
  updateTweens(now);
  updateCamera();
  // 带面纹理与滚轮：与原料行进方向一致（从右往左）
  beltTex.offset.x+=dt*.28;
  rollers.forEach(r=>r.rotateZ(dt*3.1));
  if(WORKER.visible) WORKER.userData.wheels.forEach(w=>w.rotateZ(-dt*4.2));
  MACHINES.forEach(m=>m.update(dt));
  S.raws.forEach(o=>{
    if(o.userData.state!=='idle') return;
    const goal=(o===S.hover)?1.18:1;
    let s=o.scale.x, v=o.userData.vs||0;
    v+=(goal-s)*.15; v*=.76; s+=v;
    o.scale.setScalar(clamp(s,.2,1.5)); o.userData.vs=v;
    o.position.y=o.userData.home.y+Math.sin(S.time*1.6+o.userData.bob)*.045;
    o.rotation.y=Math.sin(S.time*.8+o.userData.bob)*.13;
  });
  S.products.forEach((p,i)=>{
    if(p.userData.state!=='product') return;
    p.position.y=productSlot(i).y+Math.sin(S.time*1.5+p.userData.bob)*.04;
    p.rotation.y=Math.sin(S.time*.65+p.userData.bob)*.12;
  });
  decor.forEach(p=>{
    const u=p.userData, t=S.time;
    if(u.kind==='cloud'){
      p.position.x=u.bx+Math.sin(t*u.sp+u.ph)*1.7;
      p.position.y=u.base+Math.sin(t*u.sp*.7+u.ph)*.30;
    }else if(u.kind==='bokeh'){
      p.position.y=u.base+Math.sin(t*u.sp+u.ph)*.48;
      p.material.opacity=.10+.10*(.5+.5*Math.sin(t*u.sp*1.3+u.ph));
      p.scale.setScalar(u.s0*(.85+.15*Math.sin(t*u.sp+u.ph)));
    }else if(u.kind==='hill'){
      p.position.x=Math.sin(t*u.sp+u.ph)*.55;
    }else if(u.kind==='petal'){
      p.position.y=u.base-Math.sin(t*u.sp+u.ph)*1.15;
      p.position.x=u.bx+Math.sin(t*u.sp*.6+u.ph)*1.05;
      p.rotation.z+=dt*u.rot; p.rotation.y+=dt*.7;
    }
  });
  if(S.drag){
    const s=1+Math.sin(S.time*7)*.07;
    dropRing.scale.set(s,s,1);
  }else{
    dropRing.material.opacity=lerp(dropRing.material.opacity,0,.12);
  }
  renderer.render(scene,camera);
}
requestAnimationFrame(animate);
/* 兜底驱动：切到后台标签页、或浏览器把 rAF 暂停时，仍按墙钟时间推进补间，
   保证加工流程不会卡在半路；补间本身是幂等的，与 rAF 重复调用也安全。 */
setInterval(()=>{
  const now=performance.now();
  if(now-lastTweenNow>150) updateTweens(now);
},80);
setTimeout(()=>loadEl.classList.add('hide'),420);

/* 只读调试接口，便于自动化冒烟验证 */
window.__factory={S,camera,scene,FM,GM,WORKER,rawHome,productSlot,dropMinX,isDropZone,
  buildCustomRule,parseFormula,runDomainLab,haulProducts,typeset,RULES,
  DOM_G,domSolvable,domPct,decor,SLOT_X,
  get trayX(){return TRAY_X;}, get trayZ(){return TRAY_Z;}, get prodX(){return PROD_X;},
  get tweenCount(){return tweens.length;}};

})();
