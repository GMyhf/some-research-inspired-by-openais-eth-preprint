import Paper7.NativeValueFixedDensityHardness
import Paper7.GlobalParityClockedVerifier

/-! A verifier with zero witness width has one possible witness. Its
actual timed ordinary evaluation is sufficient in the parsimonious root
reduction, which therefore also covers zero-coefficient #P presentations. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFRoot
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
  WordSimulation.MultiTape GlobalParityClockedVerifier ReductionLanguages NativeDfsLeaf
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 700000

def emptyRequest (x:Input):Input:=ReductionLanguages.pair x (fun _:Fin 0=>false)
def zeroAnswer (V:Verifier) (x:Input):Bool:=timed V.decider V.coefficient V.degree (emptyRequest x)

theorem original_clock (V:Verifier) (x:Input):timed V.decider V.coefficient V.degree x=true ↔ Accepts V.decider x:=by
  obtain ⟨t,le,stop,ok⟩:=accepts_clock V.decider _ V.halts x
  have same:timed V.decider V.coefficient V.degree x=(run V.decider.machine (V.decider.initial x) t).register V.decider.accept:=
    capped ⟨t,le,stop,rfl⟩
  rw [same];exact ok

theorem empty_file:Prints Fields.bits (Fields.bits∘emptyRequest):=by
  apply ((copy Fields.bits).both (constant Fields.bits [])).congr
  intro x;simp only [Function.comp_apply,emptyRequest,ShortWitness.original_pair,List.ofFn_zero]

theorem zero_count (V:Verifier) (d:ℕ) (x:Input):ReductionLanguages.paths V 0 d x=
    if zeroAnswer V x then 1 else 0:=by
  unfold ReductionLanguages.paths
  let count:=fun k:ℕ=>Nat.card {y:Fin k→Bool//Accepts V.decider (ReductionLanguages.pair x y)}
  change count (0*(x.1+1)^d)=_
  rw [Nat.zero_mul]
  let P:=fun y:Fin 0→Bool=>Accepts V.decider (ReductionLanguages.pair x y)
  let z:Fin 0→Bool:=fun _=>false
  have h:zeroAnswer V x=true ↔P z:=original_clock V (emptyRequest x)
  change Nat.card {y//P y}=if zeroAnswer V x then 1 else 0
  by_cases yes:zeroAnswer V x=true
  · rw [if_pos yes];exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨z,h.mp yes⟩⟩⟩
  · rw [if_neg yes]
    letI:IsEmpty {y//P y}:=⟨fun t=>yes (h.mpr ((Subsingleton.elim t.val z) ▸ t.property))⟩
    exact Nat.card_of_isEmpty

theorem zero_fp (V:Verifier) (d:ℕ):CountFP (ReductionLanguages.paths V 0 d):=by
  have flag:Prints Fields.bits (fun x=>[zeroAnswer V x]):=empty_file.then_ ((simulated V.decider V.coefficient V.degree).reindex emptyRequest)
  apply (MaskFile.choose flag (constant Fields.bits (Fields.natField 1)) (constant Fields.bits (Fields.natField 0))).congr
  intro x;rw [zero_count];cases zeroAnswer V x <;>rfl

end Paper7.NativeValueOracle.CNFRoot
#print axioms Paper7.NativeValueOracle.CNFRoot.original_clock
#print axioms Paper7.NativeValueOracle.CNFRoot.zero_fp
