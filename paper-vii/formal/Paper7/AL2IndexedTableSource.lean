import Paper7.AL2IndexedDispatch
import Paper7.MainUniformRasterWorker

/-! The table source contains only its numerical opcode and the two
precision parameters. The original operand pair is obtained by
splitting a single physical row counter at the first demand. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open RegionHierarchy.Square.Arithmetic (bits length_bits)
open CircuitLanguages CircuitLanguages.Preparation

structure Spec where
  k : Kind
  h : ℕ
  a : ℕ

def params (p:ℕ×ℕ):Files.Word:=pair (tally p.1) (tally p.2)
def Spec.header (p:Spec):Files.Word:=Fields.unary p.k.code.val++params (p.h,p.a)
def Spec.xw (p:Spec):ℕ:=(arity p.k p.h p.a).1
def Spec.yw (p:Spec):ℕ:=(arity p.k p.h p.a).2
def Spec.width (p:Spec):ℕ:=p.xw+p.yw
def Spec.data (p:Spec) (i:ℕ):Data:=⟨p.h,p.a,i%2^p.xw,i/2^p.xw⟩
def Spec.word (p:Spec) (i:ℕ):Files.Word:=
  if good p.k (p.data i) then true::encode p.h (value p.k (p.data i)) else false::bits p.h 0

theorem from_header (f:Spec→Files.Word) (each:∀k,Prints params (fun v=>f ⟨k,v.1,v.2⟩)):
    Prints Spec.header f:=by
  let oid:=fun j:Fin 7=>fun v:ℕ×ℕ=>f ⟨decodeKind j,v.1,v.2⟩
  have z:=finite_file 7 (fun _=>params) oid (fun j=>each (decodeKind j))
  let g:=fun p:Spec=>(p.k.code,(p.h,p.a))
  exact (z.reindex g).congr (fun p=>by simp only [Function.comp_apply,g,oid,decoded])

theorem read_height:Prints Spec.header (fun p=>tally p.h):=
  from_header _ (fun _=>(copy params).first)
theorem read_extra:Prints Spec.header (fun p=>tally p.a):=
  from_header _ (fun _=>(copy params).second)
theorem read_tag:Prints Spec.header (fun p=>Fields.unary p.k.code.val):=
  from_header _ (fun k=>constant _ (Fields.unary k.code.val))

private theorem minimum:Prints params (fun v=>tally (min v.1 v.2)):=by
  have h:Prints params (fun v=>tally v.1):=(copy params).first
  have a:Prints params (fun v=>tally v.2):=(copy params).second
  have d:Prints params (fun v=>tally (v.1-v.2)):=((h.both a).then_ (difference _ _)).congr (by
    intro v;simp only [tally,List.length_replicate])
  apply ((h.both d).then_ (difference _ _)).congr;intro v
  simp only [tally,List.length_replicate]
  congr 1;omega

theorem read_xwidth:Prints Spec.header (fun p=>tally p.xw):=by
  apply from_header;intro k
  cases k with
  | add | sub | mul | inverse=>exact (copy params).first
  | extend=>exact minimum
  | shift | division=>exact (copy params).second.tallyAdd (copy params).first

theorem read_ywidth:Prints Spec.header (fun p=>tally p.yw):=by
  apply from_header;intro k
  cases k with
  | add | sub | mul=>exact (copy params).first
  | extend | inverse | shift=>exact constant _ []
  | division=>exact (copy params).second.tallyAdd (copy params).first

theorem read_width:Prints Spec.header (fun p=>tally p.width):=read_xwidth.tallyAdd read_ywidth

theorem raster_request:Prints (fun j:UniformStream.Raster.Rows Spec.width=>UniformStream.Raster.request Spec.header Spec.width j.1 j.2.val)
    (fun j=>raw j.1.k (j.1.data j.2.val)):=by
  let src:=fun j:UniformStream.Raster.Rows Spec.width=>UniformStream.Raster.request Spec.header Spec.width j.1 j.2.val
  let x:=fun j:UniformStream.Raster.Rows Spec.width=>j.1.xw
  let y:=fun j:UniformStream.Raster.Rows Spec.width=>j.1.yw
  let n:=fun j:UniformStream.Raster.Rows Spec.width=>j.2.val
  have head_:Prints src (Spec.header∘Sigma.fst):=(copy src).first
  have w:=head_.then_ (read_xwidth.reindex Sigma.fst)
  have ctr:Prints src (fun j=>bits (x j+y j) (n j)):=(copy src).second
  have split_:=split_residue src x y n w ctr
  have request_:=(head_.then_ (read_height.reindex Sigma.fst)).both
    ((head_.then_ (read_extra.reindex Sigma.fst)).both split_)
  apply ((head_.then_ (read_tag.reindex Sigma.fst)).append request_).congr
  intro j
  simp only [Function.comp_apply,raw,body,Spec.data,Spec.xw,Spec.yw,x,y,n,bits,low_mod]

theorem raster_word:Prints (fun j:UniformStream.Raster.Rows Spec.width=>UniformStream.Raster.request Spec.header Spec.width j.1 j.2.val)
    (fun j=>j.1.word j.2.val):=by
  let src:=fun j:UniformStream.Raster.Rows Spec.width=>UniformStream.Raster.request Spec.header Spec.width j.1 j.2.val
  let inp:=fun j:UniformStream.Raster.Rows Spec.width=>(j.1.k,j.1.data j.2.val)
  let valid:=fun j:UniformStream.Raster.Rows Spec.width=>good (inp j).1 (inp j).2
  let word:=fun j:UniformStream.Raster.Rows Spec.width=>encode j.1.h (value (inp j).1 (inp j).2)
  have row_:Prints src (fun j=>output (inp j).1 (inp j).2):=raster_request.then_ (indexed_cell.reindex inp)
  have data_:Prints src (fun j=>valid j::(if valid j then word j else [])):=row_.congr (by
    intro j;dsimp only [output];change (if valid j then true::word j else [false])=_
    cases valid j <;> rfl)
  have flag:=data_.then_ (NativeDfsLeaf.MaskFile.takeBit valid _)
  have hdr:Prints src (Spec.header∘Sigma.fst):=(copy src).first
  have z:=NormalBarrier.BinaryModulus.Physical.Slice.zeros (hdr.then_ (read_height.reindex Sigma.fst))
  apply (NativeDfsLeaf.MaskFile.choose flag row_ (z.tag false)).congr;intro j
  change (if valid j then (if valid j then true::word j else [false]) else false::bits j.1.h 0)=_
  change _=(if valid j then true::word j else false::bits j.1.h 0)
  cases valid j <;> rfl

theorem word_size (p:Spec) (i:ℕ):(p.word i).length=p.h+1:=by
  unfold Spec.word;split <;> simp only [List.length_cons,encode,BitStream.low_length,List.length_nil,Nat.add_zero,length_bits]

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.raster_word
#print axioms Paper7.EffectivePrecision.Indexed.word_size
