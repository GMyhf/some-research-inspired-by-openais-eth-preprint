import Paper7.CircuitOracleRelativeLocal
import Paper7.ReductionCountingModel

/-! Counts of real, polynomially bounded paired oracle-verifier witnesses. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity
open ReductionLanguages

noncomputable def paths (V : Complexity.Verifier A) (c d : ℕ) (x : Input):ℕ:=
  Nat.card {y : Fin (c*(x.1+1)^d)→Bool // Accept A V.device (pair x y)}
def SharpP (A : Word→Bool) (f : Input→ℕ):Prop:=∃V : Complexity.Verifier A,∃c d : ℕ,∀x,f x=paths V c d x
theorem paths_sharp (V : Complexity.Verifier A) (c d : ℕ):SharpP A (paths V c d):=⟨V,c,d,fun _=>rfl⟩

def embedded (A : Word→Bool) (V : ReductionLanguages.Verifier):Complexity.Verifier A:=
  ⟨_,_,localMachine V.decider,V.coefficient,V.degree,by
    intro x;obtain ⟨t,ht,stop⟩:=V.halts x
    exact ⟨t,ht,(local_observed V.decider A x t stop).1⟩⟩
theorem embedded_accept (A : Word→Bool) (V : ReductionLanguages.Verifier) (x : Input):
    Accept A (embedded A V).device x↔Accepts V.decider x:=by
  obtain ⟨t,_,stop,value⟩:=accepts_clock V.decider _ V.halts x
  obtain ⟨halt,agree⟩:=local_observed V.decider A x t stop
  exact (observed x t halt).symm.trans ((congrArg (fun b:Bool=>b=true) agree).to_iff.trans value)
theorem same_paths (A : Word→Bool) (V : ReductionLanguages.Verifier) (c d : ℕ) (x : Input):
    paths (embedded A V) c d x=ReductionLanguages.paths V c d x:=by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _=>embedded_accept A V _)
theorem lift_count (A : Word→Bool) (f : Input→ℕ) (member : ReductionLanguages.SharpP f):SharpP A f:=by
  obtain ⟨V,c,d,same⟩:=member
  exact ⟨embedded A V,c,d,fun x=>(same x).trans (same_paths A V c d x).symm⟩

end Paper7.CircuitLanguages.Relativized.Complexity
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.same_paths
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.lift_count
