import Paper7.PermissionBarePrefixMachine
import Paper7.NativePhysicalBinaryRead
import Paper7.CircuitLanguageResidueSlices

/-! Enumerate the actual tests in a fixed relation, then count every
true bit. The entire one-hot final count and its read address are
derived from the candidate's polynomial workspace. -/
namespace Paper7.NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages.Preparation PermissionBareRecordRelation PermissionBarePrefixMachine
open PermissionExposedShiftMachine PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

def fill (n b src:Term k) (p:Rel (k+1)):Family k:=ResidueSlices.paint n b (p.compile src.up)
theorem filled (n b src:Term k) (p:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (safe:src.eval v≤b.eval v):
    let out:=rows 0 m ((fill n b src p).rows v)
    agree (b.eval v) out m ∧ ∀i<n.eval v,out (b.eval v+i:ℕ)=decide (p.holds (extend v i) m (src.eval v)):=by
  have one (i:ℕ):PermissionExposedPackingFormula.Means (p.compile src.up) (extend v i) m (src.eval v)
      (p.holds (extend v i) m (src.eval v)):=by simpa only [Term.lifted] using p.compiled src.up (extend v i) m
  obtain ⟨bits,keep⟩:=ResidueSlices.painted n b (p.compile src.up) v m (fun i _=>((p.compile src.up).tree (extend v i)).increase safe (one i).1)
  refine ⟨keep,fun i hi=>(bits ⟨i,hi⟩).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];exact (one i).2

def count (n b src:Term k) (p:Rel (k+1)):Family k:=.seq (fill n b src p) (grid b n)
def workspace (n:Term k):Term k:=(n.plus (.constant 1)).plus ((wide n).plus ((wide n).times (wide n)))
def width (n:ℕ):ℕ:=n+1+(n+1+(n+1)*(n+1))
def address (b n j:ℕ):ℕ:=spot (b+n+1+(n+1)) (n+1) n j
def lookup (b n j:Term k):Term k:=cellT (gridA b n) (wide n) n j
theorem fee (n:Term k) (v:Fin k→ℕ):(workspace n).eval v=width (n.eval v):=by
  simp only [workspace,width,wide,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem location (b n j:Term k) (v:Fin k→ℕ):(lookup b n j).eval v=address (b.eval v) (n.eval v) (j.eval v):=located ..
theorem inside (b n j:ℕ) (hj:j≤n):address b n j<b+width n:=by
  have h:=Cuboid.inside (b+n+1+(n+1)) (n+1) 1 (n+1) n 0 j (Nat.lt_succ_self _) (by decide) (Nat.lt_succ_of_le hj)
  rw [Nat.one_mul] at h;unfold address spot width;omega

theorem counted (n b src:Term k) (p:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (safe:src.eval v≤b.eval v):
    let flags:=fun i=>decide (p.holds (extend v i) m (src.eval v))
    let out:=rows 0 m ((count n b src p).rows v)
    agree (b.eval v) out m ∧ ∀j≤n.eval v,out (address (b.eval v) (n.eval v) j)=decide (j=rank flags (n.eval v)):=by
  let flags:=fun i=>decide (p.holds (extend v i) m (src.eval v))
  let mid:=rows 0 m ((fill n b src p).rows v)
  obtain ⟨save,flags_⟩:=filled n b src p v m safe
  obtain ⟨old,result⟩:=generated b n v mid flags flags_
  dsimp only
  simp only [count,Family.rows,rows_append]
  exact ⟨fun i hi=>(old _ (hi.trans_le (Nat.le_add_right ..))).trans (save _ hi),fun j hj=>result _ le_rfl j hj⟩

theorem folded (F:Family (k+1)) (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (P:ℕ→(ℤ→Bool)→Prop) (start:P 0 m) (step_:∀j<n.eval v,∀s,P j s→P (j+1) (rows 0 s (F.rows (extend v j)))):
    P (n.eval v) (rows 0 m ((Family.each n F).rows v)):=by
  have run_ (j:ℕ) (le_:j≤n.eval v):P j (rows 0 m ((List.range j).flatMap (fun t=>F.rows (extend v t)))):=by
    induction j with
    | zero=>exact start
    | succ j ih=>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      exact step_ j (by omega) _ (ih (by omega))
  exact run_ _ le_rfl
end Paper7.NativeGraphCounter
#print axioms Paper7.NativeGraphCounter.counted
