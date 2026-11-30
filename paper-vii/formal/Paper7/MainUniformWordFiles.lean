import Paper7.MainUniformLabelSampling
import Paper7.AL2IndexedArithmetic

/-! Fixed-width signed word arithmetic and rectangular arrays for the
integer replacement walk. The arithmetic machines work modulo the
actual width, so intermediate magnitudes need no unary storage. -/
noncomputable section
namespace Paper7.MainUniform.Words
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers Labels
open FinitePrecision (Word)
open EffectivePrecision
abbrev Out {α:Type} (s:α→Files.Word) (w:α→ℕ) (a:α→ℤ):=
  Computes s (fun x=>encode (w x) (a x:Word (w x)))
def operation (o:RingOp) (a b:ℤ):ℤ:=match o with| .add=>a+b| .sub=>a-b| .mul=>a*b
theorem as_bits (w:ℕ) (v:Word w):RegionHierarchy.Square.Arithmetic.bits w v.val=encode w v:=by
  change BitStream.low w v.val []=encode w v
  rw [←encode_cast,ZMod.natCast_zmod_val]

theorem arithmetic {α:Type} (s:α→Files.Word) (w:α→ℕ) (a b:α→ℤ) (o:RingOp) (left:Out s w a) (right:Out s w b):
    Out s w (fun x=>operation o (a x) (b x)):=by
  let x:=fun i=>(a i:Word (w i));let y:=fun i=>(b i:Word (w i))
  let ctx:=fun i=>pair (encode (w i) (x i)) (encode (w i) (y i))
  have l:Prints ctx (fun i=>RegionHierarchy.Square.Arithmetic.bits (w i) (x i).val):=
    (copy ctx).first.congr (fun i=>(as_bits _ _).symm)
  have r:Prints ctx (fun i=>RegionHierarchy.Square.Arithmetic.bits (w i) (y i).val):=
    (copy ctx).second.congr (fun i=>(as_bits _ _).symm)
  have calc_:=EffectivePrecision.Indexed.ring_table ctx w (fun i=>(x i).val) (fun i=>(y i).val) o l r
  apply ((left.both right).then_ calc_.computes).congr;intro i
  dsimp only;rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  cases o <;>simp only [operation,RingOp.eval,Int.cast_add,Int.cast_sub,Int.cast_mul,x,y]

theorem nat_word {α:Type} (s:α→Files.Word) (w n:α→ℕ) (fit:∀x,n x<2^w x) (width:N s w) (digit:N s n):
    Out s w (fun x=>(n x:ℤ)):=by
  let ctx:=fun x=>pair (tally (w x)) (tally (n x))
  have p:=Hermite.little ctx w n fit (copy ctx).first (copy ctx).second
  apply ((width.both digit).then_ p.computes).congr;intro i;simp only [Int.cast_natCast]

def expansion {n:ℕ} (values:Fin n→ℤ) (j:ℕ):ℤ:=if h:j<n then values ⟨j,h⟩ else 0
theorem expanded {n:ℕ} (f:Fin n→ℤ) (i:Fin n):expansion f i.val=f i:=dif_pos i.isLt
def bank (w n:ℕ) (f:ℕ→ℤ):Files.Word:=NativeMoment.blocks n (fun j=>encode w (f j:Word w))
theorem size (w n:ℕ) (f:ℕ→ℤ):(bank w n f).length=n*w:=NativeMoment.blocks_length _ _ _ (fun _=>encode_length _)
theorem parts (w n i:ℕ) (f:ℕ→ℤ) (h:i<n):bank w n f=
    bank w i f++(encode w (f i:Word w)++bank w (n-(i+1)) (fun j=>f (i+1+j))):=by
  have e:i+1+(n-(i+1))=n:=by omega
  have eq_:=NativeHermiteMachine.Mesh.blocks_split (i+1) (n-(i+1)) (fun j=>encode w (f j:Word w))
  rw [e] at eq_
  change bank w n f=bank w (i+1) f++_ at eq_
  rw [eq_];simp only [bank,NativeMoment.blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

theorem read {α:Type} (s:α→Files.Word) (w n:α→ℕ) (f:(x:α)→Fin (n x)→ℤ) (k:(x:α)→Fin (n x))
    (width:N s w) (index:N s (fun x=>(k x).val))
    (raw:Computes s (fun x=>bank (w x) (n x) (expansion (f x)))):Out s w (fun x=>f x (k x)):=by
  let F:=fun x=>expansion (f x)
  let l:=fun x=>bank (w x) (k x).val (F x)
  let m:=fun x=>encode (w x) (F x (k x).val:Word (w x))
  let r:=fun x=>bank (w x) (n x-((k x).val+1)) (fun j=>F x ((k x).val+1+j))
  have off:N s (fun x=>(l x).length):=(mul index width).congr (fun x=>by simp only [l,size])
  have mid:N s (fun x=>(m x).length):=width.congr (fun x=>congrArg tally (encode_length ..).symm)
  have data_:Computes s (fun x=>l x++(m x++r x)):=raw.congr (fun x=>parts _ _ _ _ (k x).isLt)
  apply (between off mid data_).congr;intro x;simp only [m,F,expanded]

theorem write {α:Type} (s:α→Files.Word) (w n:α→ℕ) (f:(x:α)→Fin (n x)→ℤ)
    (pos:∀x,0<n x) (count:N s n)
    (entry:Out (fun q:Σx,Fin (n x)=>pair (s q.1) (tally q.2.val)) (w∘Sigma.fst) (fun q=>f q.1 q.2)):
    Computes s (fun x=>bank (w x) (n x) (expansion (f x))):=by
  let data:=fun x j=>encode (w x) (expansion (f x) j:Word (w x))
  have step:Computes (fun q:Σx,Fin (n x)=>pair (s q.1) (tally q.2.val)) (fun q=>data q.1 q.2.val):=
    entry.congr (fun q=>by simp only [data,expanded,Function.comp_apply])
  exact ((copy s).computes.both count).then_ (Computes.batch s n data pos step)
end Paper7.MainUniform.Words
#print axioms Paper7.MainUniform.Words.arithmetic
#print axioms Paper7.MainUniform.Words.read
