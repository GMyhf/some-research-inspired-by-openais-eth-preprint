import Paper7.CircuitLanguageExactWidthSource
import Paper7.CircuitLanguageCountReduction

/-! A fixed verifier and an independently supplied exact witness length
share one physical printer for all x,m, including the empty witness.
The target has only the m original assignment bits and keeps them in
their original order. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open Relativized WordSimulation.MultiTape ReductionLanguages NativeBoolean
def circuitFile (V : Verifier) (x : Input) (m : ℕ):=BinaryCode.query (target V x m)

theorem request_size (x : Input) (m : ℕ):(request x m).1≤3*(x.1+m+2):=by
  change (Fields.natField m++Fields.bits x).length≤_
  rw [List.length_append,Fields.field_size]
  have H:=Nat.log2_le_self m
  simp only [Fields.width,Fields.bits,List.length_ofFn];omega

theorem constructed (V : Verifier):∃D : Decider,∃o : Fin D.k,∃K d : ℕ,∀x m,
    Decoder.At D o (request x m) (circuitFile V x m) (K*(x.1+m+2)^d) ∧
    (circuitFile V x m).1≤K*(x.1+m+2)^d:=by
  obtain ⟨U,o,g,C,e,second,spell⟩:=downstream V
  let budget:=fun N=>3*(N+1)+(400*(N+1)^2+1+C*(30*(N+1)+1)^e)
  have poly:PolyBound budget:=by
    unfold budget
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,d,price⟩:=poly
  refine ⟨call sourceMachine sourcePort U,slot sourcePort o,K,d,?_⟩
  intro x m
  let N:=x.1+m+1
  let intermediate_:=intermediate x m
  let A:=fee x.1 m+intermediate_.1+4
  let B:=C*(intermediate_.1+1)^e
  have a:Decoder.At sourceMachine sourcePort (request x m) intermediate_ A:=materialized x m
  have b:Decoder.At U o intermediate_ (circuitFile V x m) B:=by
    have h:=second intermediate_
    change Decoder.At U o intermediate_ (g intermediate_) B at h
    rwa [show g intermediate_=circuitFile V x m from spell x m] at h
  have both:=Decoder.thenAt a b
  have as_:A≤400*(N+1)^2:=by
    change fee x.1 m+(intermediate x m).1+4≤_
    rw [intermediate_length];exact source_price x.1 m
  have bs_:B≤C*(30*(N+1)+1)^e:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change (intermediate x m).1+1≤_;rw [intermediate_length];unfold N;omega
  have sz:(request x m).1≤3*(N+1):=request_size x m
  have bound:(request x m).1+(A+1+B)≤budget N:=by unfold budget;omega
  obtain ⟨t,ht,state⟩:=both
  have p:budget N≤K*(x.1+m+2)^d:=price N
  exact ⟨⟨t,(ht.trans (Nat.le_add_left _ _)).trans (bound.trans p),state⟩,
    (Decoder.size (Decoder.thenAt a b)).trans (bound.trans p)⟩

theorem assignments (V : Verifier) (x : Input) (m : ℕ):let D:=target V x m
    D.inputs=m ∧ D.precision=1 ∧ readDescription D.write=some D ∧ Valid (Evaluation.base m) D.body ∧
      ∀y : Fin m→Bool,BooleanDAG.eval m D.body y=true ↔ Accepts V.decider (pair x y):=by
  exact ⟨rfl,rfl,description_read _,target_legal V x m,fun y=>(BooleanDAG.semantic m (target V x m).body y).symm.trans (target_value V x y)⟩

theorem counts (V : Verifier) (x : Input) (m : ℕ):
    BooleanDAG.count m (target V x m).body=Nat.card {y : Fin m→Bool // Accepts V.decider (pair x y)}:=
  Nat.card_congr (Equiv.subtypeEquivRight (assignments V x m).2.2.2.2)

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.constructed
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.counts
