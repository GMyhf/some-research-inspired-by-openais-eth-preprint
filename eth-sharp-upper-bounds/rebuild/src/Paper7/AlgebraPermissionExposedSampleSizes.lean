import Paper7.AlgebraPermissionExposedMeasuredSigned
import Paper7.AlgebraPermissionExposedPinCount

/-! The generator obtains its exact public schedule from the numerical
sizes of the very core records it prints. The number of singleton
fillers agrees with the true physical free-segment set for every legal
layout on that core. -/
namespace Paper7.PermissionExposedSampleSizes
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedTrimmedRecords PermissionExposedPathLetters PermissionExposedSignedSerializer
  PermissionExposedOrderedBytes PermissionExposedAllocationBudget
  WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))
def edges (h k:ℕ):=(2*k+1)*h
theorem vars (x y z:ℕ):namesCount F (length x y z)=Fintype.card (Used F)+total F*length x y z:=by rw [namesCount,ports]
theorem row_count (x y z:ℕ):(formula F x y z).length=F.length+total F*length x y z:=by
  rw [formula,code_len,PermissionExposedUsed.length_,ports]
theorem occurrences (x y z:ℕ):total (formula F x y z)=edges (total F) (length x y z):=by
  let k:=length x y z;let G:=formula F x y z
  have exact_:=PermissionExposedCoreSerializer.size_ F x y z 0
  rw [PermissionIndexedFile.clause_length] at exact_
  change G.length+total G*(0+2)=F.length+total F*(0+2)+total F*(k*(2*0+5)) at exact_
  have rc:G.length=F.length+total F*k:=row_count ..
  rw [rc] at exact_
  change total G=(2*k+1)*total F
  nlinarith only [exact_]

def half_ (q R:ℕ):=R*q^2*(2*64^4)
theorem half_mass (S m:ℕ):half_ (bins S m) (cap S m)=PermissionUniversalSchedule.mass (PermissionUniversalLinearSize.exp S m)/2:=by
  let q:=bins S m;let r:=cap S m
  have eq:=identity S m
  change r*q^2*(4*64^4)=_ at eq
  have twice:2*half_ q r=r*q^2*(4*64^4):=by unfold half_;ring
  calc half_ q r = (2*half_ q r)/2:=by omega
       _ = _ := by rw [twice,eq]

noncomputable def fillers {v:ℕ} (G:CNF (Fin v)):ℕ:=PermissionExposedRun.total G/2-total G
theorem physical {v:ℕ} (G:CNF (Fin v)) (g:PermissionExposedGeometry.Geometry G):
    Fintype.card (ExposureSeats.Units g.slot)=fillers G:=by
  have e:=PermissionExposedPinCount.global_exact G g
  rw [measured] at e
  unfold fillers;omega

def eT (H k:Term d):=(((Term.constant 2).times k).plus (.constant 1)).times H
def uT (q r h:Term d):=(((r.times (q.times q)).times (.constant (2*64^4))).minus h)
theorem e_eval (h k:Term d) (v:Fin d→ℕ):(eT h k).eval v=edges (h.eval v) (k.eval v):=by
  simp only [eT,edges,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem u_eval (q r h:Term d) (v:Fin d→ℕ):(uT q r h).eval v=half_ (q.eval v) (r.eval v)-h.eval v:=by
  simp only [uT,half_,Term.times_value,Term.minus,Term.eval,Bin.eval,pow_two]

#print axioms occurrences
#print axioms physical
end Paper7.PermissionExposedSampleSizes
