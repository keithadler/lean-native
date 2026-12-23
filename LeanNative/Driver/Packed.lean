import Lean

namespace LeanNative.Algorithm.Packed

-- Lower a private ByteArray to byte accesses. The pointer never escapes its
-- owning scope. No per-store ensure_exclusive; no aliasing/alignment casts.
private def header := "\n/* E2 generated */\n"
private def word (bytes : Nat) :=
  let t := s!"uint{8*bytes}_t"
  let indices := List.range bytes
  let read := String.intercalate " | " <| indices.map fun i => s!"(({t})p[{i}] << {8*i})"
  let write := String.join <| indices.map fun i => s!"p[{i}] = (uint8_t)(x >> {8*i}); "
  "static inline " ++ t ++ " rd(const uint8_t *p){ return " ++ read ++ "; }\n" ++
  "static inline void wr(uint8_t *p," ++ t ++ " x){ " ++ write ++ "}\n"

private def loop (var stop body : String) (start := "0") (stride := "1") :=
  s!"for(size_t {var}={start}; {var}<{stop}; {var}+={stride})" ++ "{\n" ++ body ++ "\n}\n"

private def owned (name count : String) :=
  s!"lean_object *o_{name}=lean_alloc_sarray(1,{count},{count});\nuint8_t *{name}=lean_sarray_cptr(o_{name});\n"

-- Emit the tensor product of `levels` signed two-point reductions in registers.
private def group (levels : Nat) : String := Id.run do
  let width := 2^levels
  let mut code := ""
  for j in [0:width] do
    code := code ++ s!"uint32_t a{j}=rd(buf+4*(i+{j}*h));\n"
  for k in [0:levels] do
    for j in [0:width] do
      unless j.testBit k do
        let l := j+2^k
        code := code ++ "{ " ++ s!"uint32_t t=a{j}; a{j}+=a{l}; a{l}=t-a{l};" ++ " }\n"
  for j in [0:width] do
    code := code ++ s!"wr(buf+4*(i+{j}*h),a{j});\n"
  return loop "base" "n" (loop "i" "base+h" code "base") "0" s!"{width}*h"

def butterfly (expr : String) (bias : Nat) : String :=
  let load := "uint32_t x=lean_unbox_uint32(src[i]); wr(buf+4*i," ++ expr ++ ");"
  let save := s!"dst[i]=lean_box_uint32(rd(buf+4*i)+{bias.toUInt32}u);"
  let stages := "size_t h=1;if(n>=16){\n" ++ group 2 ++ "h=4;\n" ++ group 2 ++
    "h=16;}for(;h<=n/4;h*=4){\n" ++ group 2 ++ "}\nif(h<n){\n" ++ group 1 ++ "}\n"
  header ++ word 4 ++ "lean_object *e2_apply(lean_object *input){\n" ++
    "size_t n=lean_array_size(input); lean_object **src=lean_array_cptr(input);\n" ++
    owned "buf" "4*n" ++ loop "i" "n" load ++ stages ++
    "lean_object *result=input;if(!lean_is_exclusive(input)){result=lean_alloc_array(n,n);lean_dec_ref(input);} lean_object **dst=lean_array_cptr(result);\n" ++
    loop "i" "n" save ++ "lean_dec_ref(o_buf); return result;\n}\n"

private def planes (inputs : List String) : String := Id.run do
  let mut code := ""
  let mut column := inputs
  for j in [0:inputs.length.log2+1] do
    let mut next := []
    for k in [0:inputs.length] do
      let a::b::rest := column | break
      let c := rest.headD "0ULL"
      let name := s!"p{j}_{k}"
      code := code ++ s!"uint64_t {name}=({a})^({b})^({c}), c{name}=(({a})&({b}))|((({a})^({b}))&({c}));\n"
      column := rest.drop 1 ++ [name]
      next := next ++ ["c" ++ name]
    code := code ++ s!"uint64_t s{j}={column.headD "0ULL"};\n"
    column := next
  return code

private def isCount (width k : Nat) :=
  String.intercalate " & " <| (List.range width).map fun j =>
    (if k.testBit j then "" else "~") ++ s!"s{j}"

private def cell (neighbors : List String) (a b : Nat) (prev next : String) (single := false) :=
  let width := neighbors.length.log2+1
  let load := fun y x => if single then s!"rd(src+8*(x+{y}))" else s!"rd(src+8*({y}+{x}))"
  let inputs := neighbors.map fun term => Id.run do
    let mut t := term
    for y in ["row", "above", "below"] do
      for x in ["x", "prev", "nextCol"] do
        t := t.replace s!"v[{y} + {x}]!" (load y (if x == "prev" then prev else if x == "nextCol" then next else x))
    return (((t.replace "<<<" "<<").replace ">>>" ">>").replace "|||" "|")
  planes inputs ++ s!"wr(dst+8*(row+x),({isCount width a}) | (({isCount width b}) & {load "row" "x"}));\n"

def stencil (k : Nat) (neighbors : List String) (a b : Nat) : String :=
  let check := "size_t limit=lean_sarray_size(g);" ++ loop "i" "limit" "bad|=p[i];"
  let vectors := "typedef unsigned char bytes64 __attribute__((ext_vector_type(64)));\ntypedef _Bool bits64 __attribute__((ext_vector_type(64)));\n"
  let pack := loop "i" "count" "bytes64 x; __builtin_memcpy(&x,p+64*i,64); bits64 m=__builtin_convertvector(x,bits64); wr(src+8*i,__builtin_bit_cast(uint64_t,m));"
  let unpack := loop "i" "count" "bits64 m=__builtin_bit_cast(bits64,rd(src+8*i)); bytes64 x=__builtin_convertvector(m,bytes64); __builtin_memcpy(out+64*i,&x,64);"
  -- Materialize just the two wrap columns in a halo. This also removes the
  -- w-2 remainder from the vector loop. For one word, vectorize down rows.
  let row := "size_t row=y*pitch+1,above=(y?y-1:n-1)*pitch+1,below=(y+1==n?0:y+1)*pitch+1;\n" ++
    loop "x" "w" (cell neighbors a b "(x-1)" "(x+1)") ++
    "wr(dst+8*(row-1),rd(dst+8*(row+w-1)));wr(dst+8*(row+w),rd(dst+8*row));\n"
  let swap := "uint8_t *tmp=src;src=dst;dst=tmp;"
  let single := "size_t row=1,above=0,below=2;\n" ++ loop "x" "n" (cell neighbors a b "0" "0" true) ++
    "wr(dst,rd(dst+8*n));wr(dst+8*(n+1),rd(dst+8));" ++ swap
  let paddedPack := (pack.replace "count" "w").replace "p+64*i" "p+64*(y*w+i)" |>.replace "src+8*i" "src+8*(y*pitch+1+i)"
  let paddedUnpack := (unpack.replace "count" "w").replace "out+64*i" "out+64*(y*w+i)" |>.replace "src+8*i" "src+8*(y*pitch+1+i)"
  let packRows := loop "y" "n" (paddedPack ++ "wr(src+8*(y*pitch),rd(src+8*(y*pitch+w)));wr(src+8*(y*pitch+w+1),rd(src+8*(y*pitch+1)));\n")
  let packSingle := (pack.replace "src+8*i" "src+8*(i+1)") ++ "wr(src,rd(src+8*n));wr(src+8*(n+1),rd(src+8));\n"
  let output := "lean_object *o_out=g;if(!lean_is_exclusive(g)){o_out=lean_alloc_sarray(1,n*n,n*n);lean_dec_ref(g);}uint8_t *out=lean_sarray_cptr(o_out);\n"
  header ++ word 8 ++ vectors ++ "uint8_t e2_binary(lean_object *g){const uint8_t *p=lean_sarray_cptr(g); uint8_t bad=0;\n" ++
    check ++ "return bad<=1;}\nlean_object *e2_apply(size_t n,lean_object *g){\n" ++
    "size_t w=n/64,count=w*n;const uint8_t *p=lean_sarray_cptr(g);\n" ++
    "size_t pitch=w+2,bytes=8*(w==1?n+2:n*pitch);" ++
    owned "src" "bytes" ++ owned "dst" "bytes" ++
    "if(w==1){" ++ packSingle ++ loop "t" (toString k) single ++ "}else{" ++ packRows ++
    loop "t" (toString k) (loop "y" "n" row ++ swap) ++ "}\n" ++ output ++
    "if(w==1){" ++ (unpack.replace "src+8*i" "src+8*(i+1)") ++ "}else{" ++ loop "y" "n" paddedUnpack ++ "}\n" ++
    "lean_dec_ref(o_src);lean_dec_ref(o_dst);return o_out;}\n"

-- Each lane scans a contiguous piece. For a possibly negative initial best,
-- preserve the nonempty convention by seeding each lane with its first value.
private def transpose (lanes tile : Nat) := Id.run do
  let mut code := ""
  for j in [0:tile] do
    code := code ++ s!"vec v0_{j};\n"
    for z in [0:lanes/tile] do
      code := code ++ s!"__builtin_memcpy((int64_t*)&v0_{j}+{z*tile},src+{j+z*tile}*len+i,{tile}*8);\n"
  for k in [0:tile.log2] do
    let bit := 2^k
    for j in [0:tile] do
      let a := j - j% (2*bit) + j%bit
      let indices := (List.range lanes).map fun x =>
        (if x.testBit k then lanes else 0) + (x - x%(2*bit) + x%bit) + (j-a)
      let args := String.intercalate "," (indices.map toString)
      code := code ++ s!"vec v{k+1}_{j}=__builtin_shufflevector(v{k}_{a},v{k}_{a+bit},{args});\n"
  return code

def scan (expr : String) (init : Nat) (lanes := 8) :=
  let tile := 4
  let advance := String.join <| (List.range tile).map fun j =>
    "{ vec raw=v" ++ s!"{tile.log2}_{j};" ++
    "u32vec x=__builtin_convertvector((uvec)raw>>1,u32vec);vec v=__builtin_convertvector((i32vec)(" ++ expr ++
    "),vec);sum+=v;pref=mx(pref,sum);peak=mx(peak,sum-low);low=mn(low,sum);}\n"
  let join := "int64_t cross=cur+pref[j];best=maxs(best,maxs(peak[j],cross));cur=maxs(suff[j],cur+sum[j]);"
  let step := "int64_t v=elt(src[i]);cur=maxs(cur,0)+v;best=maxs(best,cur);"
  header ++ (String.join <| [("int64_t","vec"),("uint64_t","uvec"),("int32_t","i32vec"),("uint32_t","u32vec")].map fun (t,v) => s!"typedef {t} {v} __attribute__((ext_vector_type({lanes})));\n") ++
    "static inline int64_t elt(lean_object *o){uint32_t x=lean_unbox_uint32(o);return (int32_t)(" ++ expr ++ ");}\n" ++
    "static inline int64_t maxs(int64_t x,int64_t y){return x>y?x:y;}\n#define mx(x,y) ((x)>(y)?(x):(y))\n#define mn(x,y) ((x)<(y)?(x):(y))\n" ++
    "uint64_t e2_apply(lean_object *a){\nsize_t n=lean_array_size(a); lean_object **src=lean_array_cptr(a);\n" ++
    s!"int64_t cur=0,best=(int64_t){init.toUInt64}ULL;size_t len=n/{lanes*tile}*{tile};\n" ++
    "if(len){vec sum=0,pref=INT64_MIN,low=0,peak=INT64_MIN;\n#pragma clang loop unroll(disable)\n" ++
    loop "i" "len" (transpose lanes tile ++ advance) "0" (toString tile) ++ "vec suff=sum-low;\n" ++ loop "j" (toString lanes) join ++ "}\n" ++
    loop "i" "n" step s!"len*{lanes}" ++ "return (uint64_t)best;}\n"

def search (stride leaf : Nat) :=
  let child (cols up down bit : String) :=
    s!"visit({cols}^{bit},({up}|{bit})<<{stride},({down}|{bit})>>{stride})"
  let weight := s!"{leaf.toUInt64}ULL"
  let each := "while(free){uint64_t bit=free & -free; free &= free-1; total+=" ++
    child "left" "up" "down" "bit" ++ ";}\n"
  -- The column reflection involution exchanges the two shift directions.
  -- Apply it only at the empty board, where the leaf weight is constant.
  header ++ "static uint64_t visit(uint64_t left,uint64_t up,uint64_t down){\n" ++
    "uint64_t free=left & ~(up|down),total=0;\n" ++
    "if(!(left & (left-1)))return (uint64_t)__builtin_popcountll(free)*" ++ weight ++ ";\n" ++
    each ++ "return total;}\nuint64_t e2_apply(uint32_t n){if(n<2)return " ++ weight ++ ";\n" ++
    "uint64_t mask=(1ULL<<n)-1,total=0;\n" ++
    loop "j" "n/2" ("uint64_t bit=1ULL<<j;total+=" ++ child "mask" "0ULL" "0ULL" "bit" ++ ";") ++
    "total*=2;if(n&1){uint64_t bit=1ULL<<(n/2);total+=" ++ child "mask" "0ULL" "0ULL" "bit" ++ ";}return total;}\n"

def tree (m c : UInt32) (flip : Bool) :=
  let (l,r) := if flip then (1,0) else (0,1)
  let swap := if flip then "lean_object *tmp=kids[0];kids[0]=kids[1];kids[1]=tmp;" else ""
  let enter := "lean_object *t=*slot; if(!lean_is_exclusive(t))*slot=t=clone_node(t);lean_object **kids=((lean_ctor_object*)t)->m_objs;\n" ++
    "if(!lean_ptr_tag(t)){uint32_t v;__builtin_memcpy(&v,kids,4);\n" ++
    s!"v=v*{m}u+{c}u;__builtin_memcpy(kids,&v,4);return;" ++ "}\n" ++ swap
  header ++ "static __attribute__((cold,noinline)) lean_object *clone_node(lean_object *t){\n" ++
    "unsigned tag=lean_ptr_tag(t);lean_object *r=lean_alloc_ctor(tag,tag?2:0,tag?0:4);\n" ++
    "if(tag){for(unsigned j=0;j<2;j++){lean_object *v=lean_ctor_get(t,j);lean_inc_ref(v);lean_ctor_set(r,j,v);}}\n" ++
    "else lean_ctor_set_uint32(r,0,lean_ctor_get_uint32(t,0));lean_dec_ref(t);return r;}\n" ++
    "static void update(lean_object **slot);\nstatic inline __attribute__((always_inline)) void descend(lean_object **slot){" ++ enter ++
    s!"update(kids+{l});update(kids+{r});" ++ "}\n" ++
    "static void update(lean_object **slot){for(;;){" ++ enter ++
    s!"descend(kids+{l});slot=kids+{r};" ++ "}}\nlean_object *e2_apply(lean_object *t){update(&t);return t;}\n"

end LeanNative.Algorithm.Packed
