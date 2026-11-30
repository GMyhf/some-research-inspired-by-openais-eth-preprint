import Paper7.GlobalLayoutRandom
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Any measurable law of random executions, including an unbounded
random tape, induces a finite law on its realized input/output/read-set
behaviours on the finite raw input cube. -/
noncomputable section
namespace Paper7.GlobalLayout.Query
open MeasureTheory Finset
open scoped BigOperators Classical
variable {m K:ℕ}

def behaviour (c:Tree (Address m K)):(Address m K→Bool)→Bool×Finset (Address m K):=fun x=>(output x c,reads x c)
abbrev LawSpace (m K:ℕ):=Set.range (behaviour (m:=m) (K:=K))
noncomputable instance: Fintype (LawSpace m K):=Fintype.ofFinite _
instance:MeasurableSpace (LawSpace m K):=⊤
instance:MeasurableSingletonClass (LawSpace m K):=⟨fun _=>trivial⟩
def actual (c:Tree (Address m K)):LawSpace m K:=⟨behaviour c,c,rfl⟩
def representative (v:LawSpace m K):Tree (Address m K):=Classical.choose v.property
theorem represented (c:Tree (Address m K)) (x:Address m K→Bool):
    output x (representative (actual c))=output x c ∧ reads x (representative (actual c))=reads x c:=by
  have e:=congrFun (Classical.choose_spec (actual c).property) x
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem random_tape {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (c:Ω→Tree (Address m K)) (obs:Measurable (fun w=>actual (c w))) (eps:ℝ) (pos:0<K)
    (reject:∀z:Zeros m K,(∫w,(accepts (no z) (c w):ℝ) ∂μ)≤eps)
    (accept:∀(z:Zeros m K) (i:Fin m),1-eps≤∫w,(accepts (yes z i) (c w):ℝ) ∂μ):
    ∃z:Zeros m K,(m:ℝ)*(K+1)*(1-2*eps)/2≤∫w,((reads (no z) (c w)).card:ℝ) ∂μ:=by
  let f:=fun w=>actual (c w)
  let law:=Measure.map f μ
  let wgt:=fun v:LawSpace m K=>law.real {v}
  have rep (g:LawSpace m K→ℝ):average wgt g=∫w,g (f w) ∂μ:=by
    have proof:Measurable g:=measurable_of_finite _
    calc _=∫v,g v ∂law:=by rw [integral_fintype g Integrable.of_finite];rfl
         _=_:=integral_map obs.aemeasurable proof.aestronglyMeasurable
  have readout (x:Address m K→Bool):average wgt (fun v=>(accepts x (representative v):ℝ))=∫w,(accepts x (c w):ℝ) ∂μ:=by
    rw [rep];congr 1;funext w;unfold accepts;rw [(represented (c w) x).1]
  obtain ⟨z,low⟩:=sharp representative wgt (fun _=>ENNReal.toReal_nonneg) eps pos (fun z=>by rw [readout];exact reject z)
    (fun z i=>by rw [readout];exact accept z i)
  refine ⟨z,low.trans_eq ?_⟩
  rw [rep];congr 1;funext w;rw [(represented (c w) (no z)).2]

end Paper7.GlobalLayout.Query
#print axioms Paper7.GlobalLayout.Query.random_tape
