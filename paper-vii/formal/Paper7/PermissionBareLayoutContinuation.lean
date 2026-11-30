import Paper7.PermissionBarePackingFile
import Paper7.NativeFamilyGuardTemplate

/-! Recompute the measured schedule above the continuation's entire
address space. An arbitrary fixed follow-up on the real packing bank
then receives exact integer counts and keeps every earlier RAM bit. -/
namespace Paper7.PermissionBareLayoutContinuation
open NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedScheduleRun PermissionExposedMeasuredLayout PermissionExposedAllocationBudget
open PermissionExposedSourceFlags PermissionExposedAutomaticLayout
open DefinitionalCNF PermissionDiagonalOrder PermissionIndexedFile CircuitLanguages.Preparation

def sumBound (U:Term d):Term d:=(NativeFamilyGuard.parameters d).plus (boundT U)
def ceiling_ (A:Family (d+2)) (U live:Term d):Term d:=
  (feeTerm (sumBound U) (familyFee A)).plus (live.plus (.constant 1))
def run_ (A:Family (d+2)) (U Z live:Term d):Family d:=
  PermissionExposedScheduleRun.family A (ceiling_ A U live) U Z live

theorem exact_run (A:Family (d+2)) (U Z live:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (s p:ℕ)
    (lo:Z.eval v=PermissionExposedScheduleNumbers.lower s p) (hi:U.eval v=PermissionExposedScheduleNumbers.limit s p):
    agree (live.eval v) (rows 0 m ((run_ A U Z live).rows v))
      (rows 0 m (A.rows (extend (extend v (bins s p)) (cap s p)))):=by
  let c:=ceiling_ A U live;let w:=extend (extend v (bins s p)) (cap s p);let base:=c.eval v
  let next_:=rows 0 m ((PermissionExposedScheduleFields.both c U Z (boundT U)).rows v)
  obtain ⟨save,same⟩:=PermissionExposedScheduleRun.run A s p c U Z live v m lo hi
  have sv:(boundT U).eval v=6*PermissionExposedScheduleNumbers.limit s p:=by
    rw [show boundT U=(Term.constant 6).times U from rfl,Term.times_value,hi];rfl
  have where_:∀i,w i≤(sumBound U).eval v:=by
    let a:=both_fit s p
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [w,extend,Fin.lastCases_last];change cap s p≤_+(boundT U).eval v
      rw [sv];exact a.2.trans (Nat.le_add_left ..)
    · simp only [w,extend,Fin.lastCases_castSucc];refine Fin.lastCases ?_ (fun r=>?_) j
      · simp only [Fin.lastCases_last];change bins s p≤_+(boundT U).eval v
        rw [sv];exact a.1.trans (Nat.le_add_left ..)
      · simp only [Fin.lastCases_castSucc];exact (NativeFamilyGuard.parameters_bound v r).trans (Nat.le_add_right ..)
  have bnd:=family_bound A w ((sumBound U).eval v) where_
  have cover:Inside base (A.rows w):=NativeFamilyMemory.weaken bnd (by
    change _≤(feeTerm (sumBound U) (familyFee A)).eval v+(live.eval v+1)
    rw [fee_term];omega)
  have live_:live.eval v<base:=by change _<_+(live.eval v+1);omega
  intro j hj;exact (same j hj).trans (NativeFamilyMemory.congr_below base _ next_ m cover save j (hj.trans live_))

def chosen (A:Family 7) (keep:Term 4):Family 5:=
  run_ A (highT X.up M.up h) (lowT X.up M.up h) keep.up
def program (A:Family 7) (keep:Term 4):Family 4:=
  .seq PermissionExposedAutomaticLayout.program (PermissionExposedOccurrenceCounter.select_ B M L (chosen A keep))
def env {n:ℕ} (F:CNF (Fin n)):Fin 7→ℕ:=extend (extend (extend (dim F) (total F))
  (PermissionExposedRawLayoutFile.bins_ F)) (PermissionExposedRawLayoutFile.slots_ F)

theorem evaluated {n:ℕ} (F:CNF (Fin n)) (A:Family 7) (keep:Term 4) (m:ℤ→Bool):
    let v:=dim F;let data:=rows 0 m (PermissionExposedAutomaticLayout.program.rows v)
    agree (keep.eval v) (rows 0 m ((program A keep).rows v)) (rows 0 data (A.rows (env F))):=by
  let v:=dim F;let w:=extend v (total F);let raw:=rows 0 m (PermissionExposedAutomaticLayout.program.rows v)
  have hv:h.eval w=total F:=by simp only [w,h,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  obtain ⟨lo,hi⟩:=source_sizes F X.up M.up h w (Term.lifted ..) (Term.lifted ..) hv
  have hit:=PermissionExposedOccurrenceCounter.picked F B M L (chosen A keep) v rfl rfl rfl
  rw [measured] at hit
  have exec:=exact_run A (highT X.up M.up h) (lowT X.up M.up h) keep.up w raw
    (PermissionExposedGeometry.s F) (PermissionExposedGeometry.m F) lo hi
  dsimp only
  simp only [program,Family.rows,rows_append,show dim F=v from rfl,hit]
  rw [show keep.up.eval w=keep.eval v from Term.lifted ..] at exec;exact exec

end Paper7.PermissionBareLayoutContinuation
#print axioms Paper7.PermissionBareLayoutContinuation.evaluated
