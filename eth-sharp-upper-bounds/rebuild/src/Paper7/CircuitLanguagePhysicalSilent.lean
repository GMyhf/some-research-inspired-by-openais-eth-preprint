import Paper7.CircuitOracleCountIndexField
import Paper7.CircuitOracleCountDynamicHeader

/-! Compile any emitting arithmetic statement with its writes replaced
by single real local steps. The public-width pass can thus calculate a
binary width without emitting an unrequested unary prefix. -/
namespace Paper7.CircuitLanguages.Preparation.Silent
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def code : Stmt Z k→Stmt Z k
  | .skip=>.skip | .inc i=>.inc i | .dec i=>.dec i | .emit _=>.skip
  | .seq a b=>.seq (code a) (code b) | .cond i a b=>.cond i (code a) (code b)
  | .loop i a=>.loop i (code a)

def retain (s : Store Z k) (out : List Z) : Store Z k := ⟨s.reg,out⟩

theorem same {p : Stmt Z k} {s u : Store Z k} {t : ℕ} (H : Does p s t u) (out : List Z) :
    Does (code p) (retain s out) t (retain u out) := by
  induction H with
  | skip=>exact Does.skip _
  | emit=>exact Does.skip _
  | inc=>exact Does.inc ..
  | dec=>exact Does.dec ..
  | seq P Q a b=>exact Does.seq a b
  | yes zero P a=>exact Does.yes zero a
  | no nz P a=>exact Does.no nz a
  | stop z=>exact Does.stop z
  | again nz P Q a b=>exact Does.again nz a b

end Paper7.CircuitLanguages.Preparation.Silent
#print axioms Paper7.CircuitLanguages.Preparation.Silent.same
