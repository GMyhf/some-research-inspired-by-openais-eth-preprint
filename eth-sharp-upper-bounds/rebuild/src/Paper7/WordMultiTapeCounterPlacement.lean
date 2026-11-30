import Paper7.WordMultiTapeCounterBounds
import Paper7.WordMultiTapeEmbedding

/-! Place a verified finite counter kernel into a larger fixed register
bank. The proof preserves every unselected register and exact step count. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
namespace Placement
open MultiTape.Placement

def rename (E : Layout k K) : Stmt Z k→Stmt Z K
  | .skip=>.skip
  | .inc i=>.inc (E.slot i)
  | .dec i=>.dec (E.slot i)
  | .emit x=>.emit x
  | .seq a b=>.seq (rename E a) (rename E b)
  | .cond i a b=>.cond (E.slot i) (rename E a) (rename E b)
  | .loop i a=>.loop (E.slot i) (rename E a)

def fill (E : Layout k K) (base : Fin K→ℕ) (s : Store Z k) : Store Z K :=
  ⟨fun j=>(E.lookup j).elim (base j) s.reg,s.out⟩

@[simp] theorem fill_at (E : Layout k K) (base : Fin K→ℕ) (s : Store Z k) (i : Fin k) :
    (fill E base s).reg (E.slot i)=s.reg i := by simp [fill,E.lookup_slot]

theorem fill_unused (E : Layout k K) (base : Fin K→ℕ) (s : Store Z k) (j : Fin K)
    (unused : E.lookup j=none) : (fill E base s).reg j=base j := by simp [fill,unused]

theorem fill_set (E : Layout k K) (base : Fin K→ℕ) (s : Store Z k) (i : Fin k) (v : ℕ) :
    fill E base (s.set i v)=(fill E base s).set (E.slot i) v := by
  ext j
  · cases h:E.lookup j with
    | none=>
      have ne:j≠E.slot i:=by intro eq;subst j;rw [E.lookup_slot] at h;cases h
      simp [fill,Store.set,update,h,ne]
    | some a=>
      have eq:E.slot a=j:=E.slot_lookup j a h
      subst j
      simp [fill,Store.set,update,E.lookup_slot,E.injective.eq_iff]
  · rfl

theorem fill_emit (E : Layout k K) (base : Fin K→ℕ) (s : Store Z k) (x : Z) :
    fill E base {s with out:=s.out++[x]}={fill E base s with out:=(fill E base s).out++[x]} := rfl

theorem exact {c : Stmt Z k} {s t : Store Z k} (h : Does c s n t)
    (E : Layout k K) (base : Fin K→ℕ) : Does (rename E c) (fill E base s) n (fill E base t) := by
  induction h with
  | skip s=>exact Does.skip _
  | inc s i=>
    change Does (.inc (E.slot i)) _ 1 (fill E base (s.set i (s.reg i+1)))
    rw [fill_set,←fill_at E base s i]
    exact Does.inc _ _
  | dec s i=>
    change Does (.dec (E.slot i)) _ 1 (fill E base (s.set i (s.reg i-1)))
    rw [fill_set,←fill_at E base s i]
    exact Does.dec _ _
  | emit s x=>rw [fill_emit];exact Does.emit _ _
  | seq _ _ ia ib=>exact Does.seq ia ib
  | yes zero _ ih=>exact Does.yes (by simpa using zero) ih
  | no nonzero _ ih=>exact Does.no (by simpa using nonzero) ih
  | stop zero=>exact Does.stop (by simpa using zero)
  | again nonzero _ _ ia ib=>exact Does.again (by simpa using nonzero) ia ib

theorem size (E : Layout k K) (c : Stmt Z k) : (rename E c).size=c.size := by
  induction c <;> simp_all [rename,Stmt.size]

#print axioms exact
end Placement
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
