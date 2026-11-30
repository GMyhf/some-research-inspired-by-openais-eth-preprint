import Paper7.NativeFieldBranch

/-! A bounded scan selects exactly one actual source instantiation
from a retained binary field. Every other candidate leaves the entire
live state unchanged, so no extra nondeterministic choice is introduced. -/
namespace Paper7.NativeFieldChoice
open NativeBinary NativeJetBinaryPower NativeFamilyBounds WordSimulation.MultiTape
  Interpreter Flat CounterCode.Stmt.Emitter

def candidate (F:Family (k+1)) (s a b:Term k):Family (k+1):=
  NativeFieldBranch.code F s.up (.var (Fin.last k)) a.up b.up
def scanRows (F:Family (k+1)) (s a b:Term k) (v:Fin k→ℕ) (count:ℕ):List Row:=
  (List.range count).flatMap (fun j=>(candidate F s a b).rows (extend v j))
def loopT (F:Family (k+1)) (s N a b:Term k):Family k:=.each N (candidate F s a b)

theorem padded_injective (w x y:ℕ) (hx:x<2^w) (hy:y<2^w):
    (BitStream.low w x []).reverse=(BitStream.low w y []).reverse ↔ x=y:=by
  constructor
  · intro h
    have e:=congrArg exponent h
    rwa [padded_exact _ _ hx,padded_exact _ _ hy] at e
  · rintro rfl;rfl

theorem prefix_value (F:Family (k+1)) (s a b:Term k) (v:Fin k→ℕ)
    (N K x:ℕ) (m:ℤ→Bool) (width:N≤2^(s.eval v+1)) (chosen:x<N)
    (inside:∀u,u<N → Inside K (F.rows (extend v u)))
    (frozen:K≤a.eval v) (fits:a.eval v+s.eval v+1≤b.eval v+1)
    (input:view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) x []).reverse)
    (count:ℕ) (counted:count≤N):
    ∀j:ℕ,j≤b.eval v → rows 0 m (scanRows F s a b v count) j=
      if x<count then rows 0 m (F.rows (extend v x)) j else m j:=by
  induction count with
  | zero=>intro j hj;simp only [scanRows,List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,if_false]
  | succ count ih=>
    have before:=ih (by omega)
    have stepInside:Inside (b.eval v+1) (F.rows (extend v count)):=
      NativeFamilyMemory.weaken (inside count (by omega)) (by omega)
    let current:=rows 0 m (scanRows F s a b v count)
    have kept:view current (a.eval v) (s.eval v+1)=view m (a.eval v) (s.eval v+1):=by
      apply view_congr
      intro i hi
      have previous:=before (a.eval v+i) (by omega)
      by_cases hit:x<count
      · rw [if_pos hit,NativeFamilyMemory.after K _ m (inside x chosen) _ (by omega)] at previous
        exact previous
      · rwa [if_neg hit] at previous
    have step_:=NativeFieldBranch.value F s.up (.var (Fin.last k)) a.up b.up
      (extend v count) current
      (by simpa only [Term.lifted] using fits)
      (by simpa only [Term.lifted] using stepInside)
    dsimp only at step_
    simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last] at step_
    have eq_:(view current (a.eval v) (s.eval v+1)=
        (BitStream.low (s.eval v+1) count []).reverse) ↔ x=count:=by
      rw [kept,input]
      exact padded_injective _ _ _ (chosen.trans_le width) (lt_of_lt_of_le (by omega) width)
    intro j hj
    have stepj:=step_ j hj
    have split_:scanRows F s a b v (count+1)=scanRows F s a b v count++
        (candidate F s a b).rows (extend v count):=by
      simp only [scanRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split_,rows_append]
    change rows 0 current ((candidate F s a b).rows (extend v count)) j=_
    change rows 0 current ((candidate F s a b).rows (extend v count)) j=_ at stepj
    rw [stepj]
    by_cases now:x=count
    · have notbefore:¬x<count:=by omega
      have same:∀i:ℕ,i<b.eval v+1 → current i=m i:=by
        intro i hi
        exact (before i (by omega)).trans (if_neg notbefore)
      have samebody:=NativeFamilyMemory.congr_below (b.eval v+1)
        (F.rows (extend v count)) current m stepInside same j (by omega)
      rw [if_pos (eq_.mpr now),samebody,if_pos (by omega : x<count+1),now]
    · have off:¬view current (a.eval v) (s.eval v+1)=
          (BitStream.low (s.eval v+1) count []).reverse:=fun h=>now (eq_.mp h)
      rw [if_neg off]
      change rows 0 m (scanRows F s a b v count) j=_
      rw [before j hj]
      by_cases earlier:x<count
      · rw [if_pos earlier,if_pos (by omega : x<count+1)]
      · rw [if_neg earlier,if_neg (by omega : ¬x<count+1)]

theorem loop_value (F:Family (k+1)) (s N a b:Term k) (v:Fin k→ℕ)
    (K x:ℕ) (m:ℤ→Bool) (width:N.eval v≤2^(s.eval v+1)) (chosen:x<N.eval v)
    (inside:∀u,u<N.eval v → Inside K (F.rows (extend v u)))
    (frozen:K≤a.eval v) (fits:a.eval v+s.eval v+1≤b.eval v+1)
    (input:view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) x []).reverse):
    ∀j:ℕ,j≤b.eval v → rows 0 m ((loopT F s N a b).rows v) j=
      rows 0 m (F.rows (extend v x)) j:=by
  intro j hj
  have result_:=prefix_value F s a b v (N.eval v) K x m width chosen inside frozen fits input
    (N.eval v) le_rfl j hj
  simpa only [if_pos chosen] using result_

#print axioms prefix_value
#print axioms loop_value
end Paper7.NativeFieldChoice
