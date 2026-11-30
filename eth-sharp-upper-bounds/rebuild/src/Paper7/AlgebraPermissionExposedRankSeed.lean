import Paper7.AlgebraPermissionExposedVerdictArray
import Paper7.AlgebraPermissionExposedRankCells

/-! Initialize the rank scan from the original unused flags.
The unit word and the fixed zero bit are printed on the work tape.
The source bits are complemented by actual Boolean rows. -/
namespace Paper7.PermissionExposedRankSeed
open PermissionExposedVerdictArray WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueVerdict NativeBinary

def negRow (flags dst:Term d):Family (d+1):=gateTemplate (nth flags) (nth flags) (nth dst) (fun b _=>!b)
def invert (n flags dst:Term d):Family d:=.each n (negRow flags dst)
theorem inverted (n flags dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:flags.eval v+n.eval v≤dst.eval v):
    let z:=rows 0 m ((invert n flags dst).rows v)
    (∀i<n.eval v,z (dst.eval v+i:ℕ)=!m (flags.eval v+i:ℕ)) ∧ agree (dst.eval v) z m:=by
  apply PermissionExposedVerdictArray.computed (dst.eval v) n dst _ v m _ le_rfl _ m (fun _ _=>rfl)
  intro i hi r h
  obtain ⟨val_,saved⟩:=singleton (nth flags) (nth flags) (nth dst) (fun b _=>!b) (extend v i) r
  have bit:r ((nth flags).eval (extend v i))=m (flags.eval v+i:ℕ):=by rw [nth_value];exact h _ (by omega)
  exact ⟨val_.trans (congrArg (!·) bit),saved⟩

def unitRow (dst:Term d):Family (d+1):=.branch (ResidueSlices.index d) (.constant 0) (put (nth dst) true) (put (nth dst) false)
def unit_ (w dst:Term d):Family d:=.each w (unitRow dst)
theorem bits (w dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((unit_ w dst).rows v)
    (∀i<w.eval v,out (dst.eval v+i:ℕ)=(1:ℕ).testBit i) ∧ agree (dst.eval v) out m:=by
  apply PermissionExposedVerdictArray.computed (dst.eval v) w dst _ v m _ le_rfl _ m (fun _ _=>rfl)
  intro i _ r h
  have index:(ResidueSlices.index d).eval (extend v i)=i:=by simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have eq:(1:ℕ).testBit i=decide (i=0):=by rw [←Nat.pow_zero 2,Nat.testBit_two_pow];simp [eq_comm]
  by_cases z:i=0
  · subst i
    simp only [unitRow,Family.rows,index,Term.eval]
    rw [eq,decide_eq_true rfl];exact constant _ _ _ _ true r h
  · simp only [unitRow,Family.rows,index,Term.eval,if_neg z]
    rw [eq,decide_eq_false z];exact constant _ _ _ _ false r h

#print axioms inverted
#print axioms bits
end Paper7.PermissionExposedRankSeed
