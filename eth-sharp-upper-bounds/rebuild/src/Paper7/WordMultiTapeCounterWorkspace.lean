import Paper7.WordMultiTapeCounterPlacement
import Paper7.WordMultiTapeCounterOffsets

/-! A permanent register bank, a reusable kernel bank and a real copy
scratch register coexist on disjoint physical tapes. Kernel executions
preserve every permanent input and the copy scratch. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
open MultiTape.Placement (Layout)

def parent (h : ℕ) (i : Fin k) : Fin (k+h+1):=⟨i.val,by have:=i.isLt;omega⟩
def child (k : ℕ) (i : Fin h) : Fin (k+h+1):=⟨k+i.val,by have:=i.isLt;omega⟩
def scratch (k h : ℕ) : Fin (k+h+1):=Fin.last (k+h)

def localBank (k h : ℕ) : Layout h (k+h+1) where
  slot:=child k
  lookup j:=if e : k≤j.val ∧ j.val<k+h then some ⟨j.val-k,by omega⟩ else none
  lookup_slot:=by intro i;simp [child,i.isLt]
  slot_lookup:=by
    intro j i eq
    split at eq
    · simp only [Option.some.injEq] at eq
      have e:=congrArg Fin.val eq
      apply Fin.ext
      change k+i.val=j.val
      dsimp only at e
      omega
    · cases eq

def backing (p : Fin k→ℕ) (h : ℕ) (i : Fin (k+h+1)) := if e : i.val<k then p ⟨i.val,e⟩ else 0
def pack (p : Fin k→ℕ) (s : Store Z h) := Placement.fill (localBank k h) (backing p h) s

@[simp] theorem at_child (p : Fin k→ℕ) (s : Store Z h) (i : Fin h) : (pack p s).reg (child k i)=s.reg i :=
  Placement.fill_at (localBank k h) (backing p h) s i

@[simp] theorem at_parent (p : Fin k→ℕ) (s : Store Z h) (i : Fin k) : (pack p s).reg (parent h i)=p i := by
  have none_ : (localBank k h).lookup (parent h i)=none:=by simp [localBank,parent,Nat.not_le_of_lt i.isLt]
  rw [pack,Placement.fill_unused _ _ _ _ none_];simp [backing,parent,i.isLt]

@[simp] theorem at_scratch (p : Fin k→ℕ) (s : Store Z h) : (pack p s).reg (scratch k h)=0 := by
  have none_ : (localBank k h).lookup (scratch k h)=none:=by simp [localBank,scratch]
  rw [pack,Placement.fill_unused _ _ _ _ none_];simp [backing,scratch]

theorem set_child (p : Fin k→ℕ) (s : Store Z h) (i : Fin h) (v : ℕ) :
    (pack p s).set (child k i) v=pack p (s.set i v) := (Placement.fill_set (localBank k h) _ s i v).symm

theorem local_run {c : Stmt Z h} {s t : Store Z h} (p : Fin k→ℕ) (e : Does c s n t) :
    Does (Placement.rename (localBank k h) c) (pack p s) n (pack p t) := Placement.exact e _ _

theorem copy (p : Fin k→ℕ) (s : Store Z h) (i : Fin k) (j : Fin h) :
    Does (copyAdd (parent h i) (child k j) (scratch k h)) (pack p s) (7*p i+2) (pack p (s.set j (s.reg j+p i))) := by
  have ij : parent h i≠child k j:=by intro e;have H:=congrArg Fin.val e;change i.val=k+j.val at H;have:=i.isLt;omega
  have iq : parent h i≠scratch k h:=by intro e;have H:=congrArg Fin.val e;change i.val=k+h at H;have:=i.isLt;omega
  have jq : child k j≠scratch k h:=by intro e;have H:=congrArg Fin.val e;change k+j.val=k+h at H;have:=j.isLt;omega
  simpa only [at_parent,at_child,set_child] using copied (pack p s) (parent h i) (child k j) (scratch k h) ij iq jq (at_scratch p s)

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.copy
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.local_run
