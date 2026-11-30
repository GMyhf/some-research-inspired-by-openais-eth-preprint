import Paper7.NativeDfsPolynomialBatch
import Paper7.ReductionPolynomialSize

/-! S2 and S2a. Descriptions represent whole Boolean-input/bit-output
functions with declared arity. Uniform translations are real polynomial
ordinary file programs with an explicit charged size bound. Nonuniform
translations need only supply one equivalent description per source
description. -/
noncomputable section
namespace Paper7.Synthesis.Semantic
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
set_option maxHeartbeats 650000

abbrev FunctionTable:=(n:ℕ)×((Fin n→Bool)→Files.Word)
structure Model where
  Description:Type
  file:Description→Files.Word
  size:Description→ℕ
  bytes:∀d,(file d).length≤size d
  meaning:Description→FunctionTable

/-- The source may include a valid running-time certificate as part of
the finite description and its charge. -/
def Uniform (S T:Model):Prop:=∃f:S.Description→T.Description,
    Prints S.file (T.file∘f) ∧ (∀p,T.meaning (f p)=S.meaning p) ∧
    ∃K d:ℕ,∀p,T.size (f p)≤K*(S.size p+1)^d
def SizeOnly (S T:Model):Prop:=∃K d:ℕ,∀p:S.Description,∃q:T.Description,
    T.meaning q=S.meaning p ∧ T.size q≤K*(S.size p+1)^d

theorem chain_bound (A a B b:ℕ):∃C c:ℕ,∀n m:ℕ,m≤A*(n+1)^a→B*(m+1)^b≤C*(n+1)^c:=by
  have poly:PolyBound (fun n=>B*(A*(n+1)^a+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,fee⟩:=poly
  exact ⟨C,c,fun n _ le=>(Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) b)).trans (fee n)⟩

theorem Uniform.then_ {S T U:Model} (one:Uniform S T) (two:Uniform T U):Uniform S U:=by
  obtain ⟨f,x,sem,A,a,sz⟩:=one;obtain ⟨g,y,same,B,b,price⟩:=two
  obtain ⟨C,c,fee⟩:=chain_bound A a B b
  exact ⟨g∘f,x.then_ (y.reindex f),fun p=>(same (f p)).trans (sem p),C,c,
    fun p=>(price (f p)).trans (fee (S.size p) _ (sz p))⟩
theorem Uniform.forget {S T:Model} (op:Uniform S T):SizeOnly S T:=by
  obtain ⟨f,_,sem,C,c,fee⟩:=op;exact ⟨C,c,fun p=>⟨f p,sem p,fee p⟩⟩
theorem SizeOnly.then_ {S T U:Model} (one:SizeOnly S T) (two:SizeOnly T U):SizeOnly S U:=by
  obtain ⟨A,a,first⟩:=one;obtain ⟨B,b,second⟩:=two
  obtain ⟨C,c,fee⟩:=chain_bound A a B b
  refine ⟨C,c,fun p=>?_⟩
  obtain ⟨q,sem,sz⟩:=first p;obtain ⟨r,same,price⟩:=second q
  exact ⟨r,same.trans sem,price.trans (fee _ _ sz)⟩

theorem s2 (B M N:Model) (encode:Uniform B M) (unroll:Uniform M B):Uniform M N ↔ Uniform B N:=
  ⟨encode.then_,unroll.then_⟩
theorem s2_size (B M N:Model) (encode:SizeOnly B M) (unroll:SizeOnly M B):SizeOnly M N ↔ SizeOnly B N:=
  ⟨encode.then_,unroll.then_⟩

def PolynomialFamily (S:Model) (f:ℕ→S.Description):Prop:=∃C d:ℕ,∀n,S.size (f n)≤C*(n+1)^d
def UniformFamily (S:Model) (f:ℕ→S.Description):Prop:=
  Prints (fun n:ℕ=>tally n) (S.file∘f) ∧ PolynomialFamily S f
def Hard (T:Model) (f:ℕ→FunctionTable):Prop:=∀C d:ℕ,∃n:ℕ,∀q:T.Description,
    T.meaning q=f n→C*(n+1)^d<T.size q

theorem hard_no_size {B M N:Model} (f:ℕ→B.Description) (small:PolynomialFamily B f)
    (hard:Hard N (B.meaning∘f)) (encode:SizeOnly B M):¬SizeOnly M N:=by
  intro op;obtain ⟨A,a,sz⟩:=small;obtain ⟨J,e,maps⟩:=encode.then_ op
  obtain ⟨C,c,price⟩:=chain_bound A a J e
  obtain ⟨n,gap⟩:=hard C c
  obtain ⟨q,same,fee⟩:=maps (f n)
  exact (Nat.not_lt_of_ge (fee.trans (price n _ (sz n)))) (gap q same)

theorem s2a {B M N:Model} (f:ℕ→B.Description) (uniform:UniformFamily B f)
    (hard:Hard N (B.meaning∘f)) (encode:Uniform B M):¬Uniform M N:=
  fun op=>hard_no_size f uniform.2 hard encode.forget op.forget

end Paper7.Synthesis.Semantic
#print axioms Paper7.Synthesis.Semantic.s2
#print axioms Paper7.Synthesis.Semantic.s2_size
#print axioms Paper7.Synthesis.Semantic.s2a
