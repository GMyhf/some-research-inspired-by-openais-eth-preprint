import Mathlib.Logic.Relation
import Mathlib.Data.List.FinRange

namespace Paper7.CircuitBlocks.Feedback
variable {V : Type}

/-- One pivot of the Boolean transitive-closure table. -/
def pivot (R:V→V→Bool) (z:V) (a b:V):Bool:=R a b || (R a z && R z b)

theorem pivot_iff (R:V→V→Bool) (z a b:V):pivot R z a b=true ↔ R a b=true ∨ R a z=true ∧ R z b=true:=by
  simp [pivot]

variable [DecidableEq V]

def floyd (A:V→V→Bool):List V→V→V→Bool
  | [],a,b=>decide (a=b) || A a b
  | z::zs,a,b=>pivot (floyd A zs) z a b

theorem diagonal (A:V→V→Bool) (xs:List V) (i:V):floyd A xs i i=true:=by
  induction xs with
  | nil=>simp [floyd]
  | cons z zs ih=>exact (pivot_iff ..).mpr (Or.inl ih)

theorem includes (A:V→V→Bool) (xs:List V) {i j:V} (e:A i j=true):floyd A xs i j=true:=by
  induction xs with
  | nil=>simp [floyd,e]
  | cons z zs ih=>exact (pivot_iff ..).mpr (Or.inl ih)

theorem symmetric_ (A:V→V→Bool) (sym:∀i j,A i j=true→A j i=true) (xs:List V) {i j:V}
    (h:floyd A xs i j=true):floyd A xs j i=true:=by
  induction xs generalizing i j with
  | nil=>
    simp only [floyd,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
    exact h.elim (fun e=>Or.inl e.symm) (fun e=>Or.inr (sym _ _ e))
  | cons z zs ih=>
    apply (pivot_iff ..).mpr
    rcases (pivot_iff ..).mp h with old|⟨a,b⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨ih b,ih a⟩

theorem closes (A:V→V→Bool) (xs:List V) (z:V) (inside:z∈xs) (i j:V)
    (l:floyd A xs i z=true) (r:floyd A xs z j=true):floyd A xs i j=true:=by
  induction xs generalizing z i j with
  | nil=>simp at inside
  | cons h xs ih=>
    rw [List.mem_cons] at inside
    apply (pivot_iff ..).mpr
    rcases inside with rfl|there
    · rcases (pivot_iff ..).mp l with l|⟨l,_⟩ <;>rcases (pivot_iff ..).mp r with r|⟨_,r⟩ <;>exact Or.inr ⟨l,r⟩
    · rcases (pivot_iff ..).mp l with a|⟨b,c⟩ <;>rcases (pivot_iff ..).mp r with d|⟨e,f⟩
      · exact Or.inl (ih z there i j a d)
      · exact Or.inr ⟨ih z there i h a e,f⟩
      · exact Or.inr ⟨b,ih z there h j c d⟩
      · exact Or.inr ⟨b,f⟩

theorem walk (A:V→V→Bool) (xs:List V) {i j:V} (h:floyd A xs i j=true):
    Relation.ReflTransGen (fun s t=>A s t=true) i j:=by
  induction xs generalizing i j with
  | nil=>
    simp only [floyd,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|e
    · exact .refl
    · exact .single e
  | cons z zs ih=>
    rcases (pivot_iff ..).mp h with old|⟨a,b⟩
    · exact ih old
    · exact (ih a).trans (ih b)

theorem complete (A:V→V→Bool) (xs:List V) (all_:∀z,z∈xs) {i j:V}:
    floyd A xs i j=true ↔ Relation.ReflTransGen (fun s t=>A s t=true) i j:=by
  refine ⟨walk A xs,?_⟩
  intro path
  induction path with
  | refl=>exact diagonal A xs _
  | @tail b c _ step ih=>exact closes A xs b (all_ b) i c ih (includes A xs step)

end Paper7.CircuitBlocks.Feedback
#print axioms Paper7.CircuitBlocks.Feedback.complete

