import Paper7.QuantumMeasuredSource
import Paper7.NativeGraphScoreCounter

/-! A named output is open exactly when its actual measurement bit
is zero and at least one actual double-gate mark touches that wire.
The program scans the real mask and the relocated original mark bank. -/
noncomputable section
namespace Paper7.QuantumMeasuredFlags
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumIncidenceBank QuantumEndpointFile QuantumEndpointBank
open QuantumEndpointScan QuantumDoubledNames QuantumMeasuredSource NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation PermissionBarePhysicalField
open scoped Classical
def mask (n i:Term k):Term k:=((n.plus (.constant 1)).plus i)
def seen (l i:Term k):Rel k:=.ex l (any_ l.up index i.up)
def open_ (T n i:Term k):Rel k:=.and (.not (.read (mask n i))) (QuantumShiftedTests.lift_ T (seen (len T n) i))
theorem any_date (gs:List (Gate n)) (l u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (ready:Ready gs (l.eval v) C m)
    (i:Fin n) (addr:u.eval v=i.val):
    (seen l u).holds v m C ↔ ∃t,active gs t i:=by
  have at_ (t:ℕ) (fit:t<l.eval v):(any_ l.up index u.up).holds (extend v t) m C ↔active gs t i:=by
    have R:Ready gs (l.up.eval (extend v t)) C m:=by rwa [Term.lifted]
    simpa only [index_value] using any_ok l.up index u.up (extend v t) m C R
      (by rw [index_value,Term.lifted];exact fit) i (by rw [Term.lifted,addr])
  constructor
  · rintro ⟨t,ht,on_⟩;exact ⟨t,(at_ t ht).mp on_⟩
  · rintro ⟨t,on_⟩;have ht: t<l.eval v:=(active_lt gs t i on_).trans_le ready.count;exact ⟨t,ht,(at_ t ht).mpr on_⟩
theorem live_ (gs:List (Gate n)) (J:Finset (Fin n)) (T N u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (ready:Ready gs ((len T N).eval v) dst (QuantumShiftedTests.memory m (T.eval v)))
    (i:Fin n) (n_:N.eval v=n) (at_:u.eval v=i.val) (space:n+1+i.val<T.eval v) (cell:m (n+1+i.val:ℕ)=decide (i∈J)):
    (open_ T N u).holds v m (T.eval v+dst) ↔ flag gs J i.val=true:=by
  have idx:(mask N u).eval v=n+1+i.val:=by simp only [mask,Term.plus,Term.eval,Bin.eval,n_,at_]
  change (¬(_<T.eval v+dst ∧ m _=true) ∧ _)↔_
  rw [idx,and_iff_right (space.trans_le (Nat.le_add_right ..)),cell,decide_eq_true_eq,QuantumShiftedTests.interpreted,
    any_date gs _ _ _ _ _ ready i at_,used]
  exact and_comm
def init (T N:Term k):Family k:=.seq (load T N)
  (NativeGraphCounter.count N (stop T N) (stop T N) (open_ T.up N.up index))
def top (T N:Term k):Term k:=(stop T N).plus (NativeGraphCounter.workspace N)
def cell (b n i j:ℕ):=PermissionExposedShiftMachine.spot (b+n+1+(n+1)) (n+1) i j
def atR (b n i j:Term k):Term k:=PermissionExposedShiftMachine.cellT (PermissionBarePrefixMachine.gridA b n) (PermissionBarePrefixMachine.wide n) i j
theorem location (b n i j:Term k) (v:Fin k→ℕ):(atR b n i j).eval v=cell (b.eval v) (n.eval v) (i.eval v) (j.eval v):=by
  rw [atR,PermissionExposedShiftMachine.located];rfl
theorem covered (b n i j:ℕ) (hi:i≤n) (hj:j≤n):cell b n i j<b+NativeGraphCounter.width n:=by
  have h:=BooleanTree.Cuboid.inside (b+n+1+(n+1)) (n+1) 1 (n+1) i 0 j (Nat.lt_succ_of_le hi) (by decide) (Nat.lt_succ_of_le hj)
  rw [Nat.one_mul] at h;unfold cell PermissionExposedShiftMachine.spot NativeGraphCounter.width;omega
#print axioms live_
end Paper7.QuantumMeasuredFlags
end
