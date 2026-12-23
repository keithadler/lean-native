/-!
# C text of the generated kernels (experiment E1, trusted: no proof, no `LLVMAst`)

Each function here is a generic loop skeleton. The element function, the operator, the constants and the
order test are filled in from what a rule matched. `@` in a skeleton stands for the kernel's symbol.
-/

namespace LeanNative.Driver.AlgoRules

/-- Scalar expression over one input `x`. -/
inductive SE where
  | x
  | lit (v : Int)
  | bin (op : String) (a b : SE)
  deriving Repr, BEq, Inhabited

/-- Exact range over `lo ≤ x ≤ hi`; `none` if some intermediate value may leave `[-lim, lim]`. -/
def SE.interval (lo hi lim : Int) : SE → Option (Int × Int)
  | .x => ok (lo, hi)
  | .lit v => ok (v, v)
  | .bin op a b => do
    let (al, ah) ← a.interval lo hi lim
    let (bl, bh) ← b.interval lo hi lim
    match op with
    | "+" => ok (al + bl, ah + bh)
    | "-" => ok (al - bh, ah - bl)
    | "*" =>
      let ps := [al * bl, al * bh, ah * bl, ah * bh]
      ok (ps.foldl min (al * bl), ps.foldl max (al * bl))
    | "max" => ok (max al bl, max ah bh)
    | "min" => ok (min al bl, min ah bh)
    | _ => none
where ok (p : Int × Int) : Option (Int × Int) := if -lim ≤ p.1 && p.2 ≤ lim then some p else none

/-- C text; every operation is cast to `ty`, literals go through `lit`. -/
def SE.emit (ty : String) (lit : Int → String) : SE → String
  | .x => "x"
  | .lit v => lit v
  | .bin "max" a b => s!"__builtin_elementwise_max({a.emit ty lit},{b.emit ty lit})"
  | .bin "min" a b => s!"__builtin_elementwise_min({a.emit ty lit},{b.emit ty lit})"
  | .bin op a b => s!"(({ty})({a.emit ty lit}{op}{b.emit ty lit}))"

def fill (skel : String) (holes : List (String × String)) : String :=
  holes.foldl (fun s (h, v) => s.replace h v) skel

def segmentsSkel : String := r#"
/* fold over all segments of the summary (sum, best prefix, best suffix, best segment) */
static inline e1_i64 @_e(e1_i32 x0){e1_i64 x=x0;(void)x;return $ES;}
static e1_S @_scalar(e1_S s,const e1_u64*p,e1_u64 n){for(e1_u64 i=0;i<n;i++){e1_i64 v=@_e((e1_i32)(p[i]>>1));
  s.sum+=v;s.pre=e1_mx(s.pre,s.sum);s.suf=e1_mx(0,s.suf+v);s.best=e1_mx(s.best,s.suf);}return s;}
$LANES
e1_u64 @(lean_object*a){
  e1_S s={0,0,0,0};const e1_u64*p=(const e1_u64*)lean_array_cptr(a);e1_u64 n=lean_array_size(a);
  $CALL
  s=@_scalar(s,p,n);
  e1_i64 r=e1_mx((e1_i64)$B0,(e1_i64)$C+s.best);return (e1_u64)($NEG);}
"#

def segmentsLanes : String := r#"
__attribute__((always_inline)) static inline int @_chunk0(e1_S*st,const e1_u64*p,e1_u64 seg,e1_u64 cnt,int MASK){
  e1_V16 su={0},pr={0},sf={0},be={0},acc={0},z={0};
  for(e1_u64 i=0;i<seg;i+=8){
    e1_V8 r[8],t[8];
    for(int l=0;l<8;l++){e1_V8 a=*(const e1_V8*)(p+l*seg+i),b=*(const e1_V8*)(p+(l+8)*seg+i);
      r[l]=(a>>1)|((b<<31)&0xffffffff00000000ull);e1_V16 m=(e1_V16)r[l];acc|=m^(m>>31);}
    for(int l=0;l<8;l+=2){t[l]=E1_SH(r[l],r[l+1],0,8,2,10,4,12,6,14);t[l+1]=E1_SH(r[l],r[l+1],1,9,3,11,5,13,7,15);}
    for(int l=0;l<8;l+=4)for(int k=0;k<2;k++){r[l+k]=E1_SH(t[l+k],t[l+k+2],0,1,8,9,4,5,12,13);r[l+k+2]=E1_SH(t[l+k],t[l+k+2],2,3,10,11,6,7,14,15);}
    for(int k=0;k<4;k++){t[k]=E1_SH(r[k],r[k+4],0,1,2,3,8,9,10,11);t[k+4]=E1_SH(r[k],r[k+4],4,5,6,7,12,13,14,15);}
    for(int k=0;k<8;k++){e1_V16 x=(e1_V16)t[k];x=$EV;
      if(MASK)x&=((e1_V16){0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15}*(e1_i32)seg+(e1_i32)(i+k))<(e1_i32)cnt;
      su+=x;pr=E1_VM(pr,su);sf=E1_VM(z,sf+x);be=E1_VM(be,sf);}
  }
  if((e1_u32)__builtin_reduce_or(acc)>=$BOUND)return 0;
  e1_I8 a[4],b[4];e1_V16 c[4]={su,pr,sf,be};
  for(int j=0;j<4;j++){e1_V16 v=c[j];a[j]=E1_CV(E1_SH(v,v,0,4,8,12,1,5,9,13));b[j]=E1_CV(E1_SH(v,v,2,6,10,14,3,7,11,15));}
  E1_VJ(a,b);
  for(int j=0;j<4;j++){e1_I8 v=a[j];a[j]=E1_SH(v,v,0,2,4,6,-1,-1,-1,-1);b[j]=E1_SH(v,v,1,3,5,7,-1,-1,-1,-1);} E1_VJ(a,b);
  for(int j=0;j<4;j++){e1_I8 v=a[j];a[j]=E1_SH(v,v,0,2,-1,-1,-1,-1,-1,-1);b[j]=E1_SH(v,v,1,3,-1,-1,-1,-1,-1,-1);} E1_VJ(a,b);
  for(int j=0;j<4;j++){e1_I8 v=a[j];b[j]=E1_SH(v,v,1,-1,-1,-1,-1,-1,-1,-1);} E1_VJ(a,b);
  *st=e1_join(*st,(e1_S){a[0][0],a[1][0],a[2][0],a[3][0]});return 1;}
__attribute__((noinline)) static int @_chunk(e1_S*st,const e1_u64*p,e1_u64 seg){return @_chunk0(st,p,seg,0,0);}
__attribute__((noinline)) static int @_tail(e1_S*st,const e1_u64*p,e1_u64 n){
  e1_u64 b[128];__builtin_memset(b,0,sizeof b);__builtin_memcpy(b,p,n*8);return @_chunk0(st,b,8,n,1);}
"#

/-- Largest `b` such that `|x| < 2^b` keeps every lane value inside `i32` for blocks of 4104 elements. -/
def laneBits (e : SE) : Option Nat :=
  (List.range 31).reverse.find? fun b =>
    b ≥ 4 && match e.interval (-(2^b : Nat)) ((2^b : Nat) - 1) (2^31 - 1) with
      | some (lo, hi) => lo > -(2^18) && hi < 2^18
      | none => false

def segmentsC (e : SE) (isMax : Bool) (c b0 : Int) (sym : String) : String :=
  let e := if isMax then e else .bin "-" (.lit 0) e
  let sg : Int := if isMax then 1 else -1
  let bits := laneBits e
  fill segmentsSkel [
    ("$LANES", match bits with | some b => fill segmentsLanes [("$BOUND", s!"{2^b}u"),
      ("$EV", e.emit "e1_V16" fun v => s!"((e1_V16)\{0}+({v}))")] | none => ""),
    ("$CALL", if bits.isSome then
      s!"while(n>=128)\{e1_u64 seg=n/128*8;if(seg>4104)seg=4104;if(!@_chunk(&s,p,seg))s=@_scalar(s,p,16*seg);p+=16*seg;n-=16*seg;}\n  if(n>=16&&@_tail(&s,p,n))n=0;" else ""),
    ("$ES", e.emit "e1_i64" fun v => s!"((e1_i64)({v}ll))"),
    ("$B0", s!"({sg * b0}ll)"), ("$C", s!"({sg * c}ll)"), ("$NEG", if isMax then "r" else "-r"), ("@", sym)]

def divisorsSkel : String := r#"
/* all divisors in pairs (d, n/d), d <= sqrt n */
static inline e1_u64 @_g(e1_u64 x){(void)x;return $G;}
#define E1_ADD(k,q) do{acc=acc $OP @_g(k);if((q)!=(k))acc=acc $OP @_g(q);}while(0)
#define E1_LOOP(COND,T) for(;d+31<=R COND;d+=32){e1_u32 h=0;for(int j=0;j<4;j++){T;h|=b<<(8*j);} \
  while(__builtin_expect(h!=0,0)){e1_u64 k=d+__builtin_ctz(h);h&=h-1;e1_u64 q=(e1_u64)(x/(double)k);if(q*k==n)E1_ADD(k,q);}}
e1_u64 @(e1_u64 n){
  e1_u64 acc=$INITull,R=e1_isqrt(n),d=1;
  if(n<(1ull<<53)){
    double x=(double)n;e1_D8 X=(e1_D8){0}+x,e=(e1_D8){0,1,2,3,4,5,6,7}+1.0;
    E1_LOOP(&&(!E1_RCP||n/d>=(1ull<<26)),E1_TST0)
#if E1_RCP
    E1_LOOP(,E1_TST1)
#endif
    for(;d<=R;d+=8){E1_TST0;e1_u32 h=b;while(h){e1_u64 k=d+__builtin_ctz(h);h&=h-1;if(k>R)break;e1_u64 q=(e1_u64)(x/(double)k);if(q*k==n)E1_ADD(k,q);}}
  }else for(;d<=R;d++)if(n%d==0){e1_u64 q=n/d;E1_ADD(d,q);}
  return acc;}
#undef E1_ADD
#undef E1_LOOP
"#

def divisorsC (g : SE) (op : String) (init : Nat) (sym : String) : String :=
  fill divisorsSkel [("$G", g.emit "e1_u64" fun v => s!"((e1_u64){v}ull)"), ("$OP", op), ("$INIT", toString init), ("@", sym)]

def countsSkel : String := r#"
/* one pass over the bytes, four private tables */
static inline e1_u8 @_key(e1_u8 x){(void)x;return $KEY;}
lean_object* @(lean_object*ko,lean_object*a){
  if(!lean_is_scalar(ko))lean_internal_panic_out_of_memory();
  e1_u64 K=lean_unbox(ko),n=lean_sarray_size(a),i=0;const e1_u8*p=lean_sarray_cptr(a);
  e1_u32 h[4][256],t[256];__builtin_memset(h,0,sizeof h);
  for(;i+16<=n;i+=16){e1_u64 v,w;__builtin_memcpy(&v,p+i,8);__builtin_memcpy(&w,p+i+8,8);
    _Pragma("unroll") for(int k=0;k<8;k++)h[k%4][(v>>(8*k))&255]++;
    _Pragma("unroll") for(int k=0;k<8;k++)h[k%4][(w>>(8*k))&255]++;}
  for(;i<n;i++)h[0][p[i]]++;
  for(int b=0;b<256;b++)t[b]=$Zu;
  for(int b=0;b<256;b++)t[@_key((e1_u8)b)]+=$Wu*(h[0][b]+h[1][b]+h[2][b]+h[3][b]);
  lean_object*r=lean_alloc_array(K,K);e1_u64*o=(e1_u64*)lean_array_cptr(r);
  for(e1_u64 b=0;b<K;b++)o[b]=((e1_u64)t[(e1_u8)b]<<1)|1;
  return r;}
"#

def countsC (key : SE) (w z : Nat) (sym : String) : String :=
  fill countsSkel [("$KEY", key.emit "e1_u8" fun v => s!"((e1_u8){v}u)"), ("$Z", toString z), ("$W", toString w), ("@", sym)]

def firstIndexSkel : String := r#"
/* halving on a sorted array, 32 queries at a time; boxed slots keep the order of the keys */
lean_object* @(lean_object*ka,lean_object*qa){
  const e1_u64*K=(const e1_u64*)lean_array_cptr(ka),*Q=(const e1_u64*)lean_array_cptr(qa);
  e1_u64 N=lean_array_size(ka),m=lean_array_size(qa),i=0;
  lean_object*r=lean_alloc_array(m,m);e1_u64*o=(e1_u64*)lean_array_cptr(r);
  if(N==0){for(;i<m;i++)o[i]=1;return r;}
  for(;i+32<=m;i+=32){const e1_u64*b[32];for(int g=0;g<32;g++)b[g]=K;e1_u64 n=N;
    while(n>1){e1_u64 h=n/2;n-=h;e1_u64 h2=n/2;_Pragma("unroll") for(int g=0;g<32;g++){const e1_u64*t=b[g]+h;
      b[g]=__builtin_unpredictable(t[-1] $LT Q[i+g])?t:b[g];if(N>65536&&h2)__builtin_prefetch(b[g]+h2-1);}}
    for(int g=0;g<32;g++)o[i+g]=((e1_u64)(e1_u32)((b[g]-K)+(*b[g] $LT Q[i+g]))<<1)|1;}
  for(;i<m;i++){const e1_u64*b=K;e1_u64 n=N;while(n>1){e1_u64 h=n/2;b+=(b[h-1] $LT Q[i])*h;n-=h;}
    o[i]=((e1_u64)(e1_u32)((b-K)+(*b $LT Q[i]))<<1)|1;}
  return r;}
"#

def firstIndexC (strict : Bool) (sym : String) : String :=
  fill firstIndexSkel [("$LT", if strict then "<=" else "<"), ("@", sym)]

def commonC : String := r#"
typedef uint64_t e1_u64;typedef int64_t e1_i64;typedef uint32_t e1_u32;typedef int32_t e1_i32;typedef uint8_t e1_u8;
typedef e1_u64 e1_V8 __attribute__((vector_size(64),aligned(8),may_alias));
typedef e1_i32 e1_V16 __attribute__((vector_size(64)));typedef e1_i64 e1_I8 __attribute__((vector_size(64)));
typedef double e1_D8 __attribute__((vector_size(64)));typedef _Bool e1_B8 __attribute__((ext_vector_type(8)));
typedef struct{e1_i64 sum,pre,suf,best;}e1_S;
static inline e1_i64 e1_mx(e1_i64 a,e1_i64 b){return a>b?a:b;}
static inline e1_S e1_join(e1_S a,e1_S b){return (e1_S){a.sum+b.sum,e1_mx(a.pre,a.sum+b.pre),e1_mx(b.suf,b.sum+a.suf),e1_mx(e1_mx(a.best,b.best),a.suf+b.pre)};}
#define E1_SH(a,b,...) __builtin_shufflevector(a,b,__VA_ARGS__)
#define E1_CV(x) __builtin_convertvector(x,e1_I8)
#define E1_VM __builtin_elementwise_max
#define E1_VJ(a,b) do{e1_I8 s0=a[0]+b[0],s1=E1_VM(a[1],a[0]+b[1]),s2=E1_VM(b[2],b[0]+a[2]),s3=E1_VM(E1_VM(a[3],b[3]),a[2]+b[1]);a[0]=s0;a[1]=s1;a[2]=s2;a[3]=s3;}while(0)
static e1_u64 e1_isqrt(e1_u64 n){e1_u64 r=(e1_u64)__builtin_sqrt((double)n);
  if(n<(1ull<<53)){while(r*r>n)r--;while((r+1)*(r+1)<=n)r++;}
  else{while(r>n/r)r--;while(r+1<=n/(r+1))r++;}return r;}
static inline e1_u32 e1_bm(e1_I8 h){e1_B8 b=__builtin_convertvector(h,e1_B8);e1_u8 r;__builtin_memcpy(&r,&b,1);return r;}
#define E1_TST0 e1_D8 q=X/e;e1_u32 b=e1_bm((e1_I8)(q==__builtin_elementwise_trunc(q)));e+=8.0
#define E1_TST1 e1_D8 r=__builtin_ia32_rcp14pd512_mask(e,e,-1);e1_D8 t=__builtin_elementwise_fma(-r,e,(e1_D8){0}+1.0);\
  r=__builtin_elementwise_fma(r,t,r);e1_D8 q=__builtin_elementwise_roundeven(X*r);\
  e1_D8 m=__builtin_elementwise_fma(-q,e,X);e1_u32 b=e1_bm((e1_I8)(m==0.0));e+=8.0
"#

/-- `cpu` widens the kernels only; the rest of `stock.c` keeps the default target. -/
def wrapC (cpu : Option String) (code : String) : String :=
  let rcp := cpu.any (·.startsWith "znver5") || cpu.any (·.startsWith "znver4")
  let push := match cpu with
    | some c => s!"#pragma clang attribute push(__attribute__((target(\"arch={c}\"))), apply_to=function)\n"
    | none => ""
  s!"\n/* LEAN_NATIVE_E1 kernels */\n#define E1_RCP {if rcp then 1 else 0}\n" ++ push ++ commonC ++ code ++
    (if cpu.isSome then "\n#pragma clang attribute pop\n" else "\n")

end LeanNative.Driver.AlgoRules
