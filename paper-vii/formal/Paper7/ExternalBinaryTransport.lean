import Paper7.AlgebraBalancedProgram

/-! Changing the labels of free leaves preserves every binary gate, wire
reference and output. A ring homomorphism can transport the whole formal
evaluation when the new leaf values are its images. -/

namespace Paper7.BalancedFactors.LeafTransport

open SharedCircuit

variable {A B R S : Type} [CommRing R] [CommRing S]

def ref (f : A → B) {n : ℕ} : Ref A n → Ref B n
  | .leaf a => .leaf (f a)
  | .gate i => .gate i

def node (f : A → B) {n : ℕ} (g : Node A n) : Node B n :=
  ⟨g.op, ref f g.left, ref f g.right⟩

def program (f : A → B) : {n : ℕ} → Program (Node A) n → Program (Node B) n
  | _,.empty => .empty
  | _,.push old g => .push (program f old) (node f g)

variable (π : R →+* S) (f : A → B) (x : A → R) (y : B → S) (agrees : ∀ a, y (f a) = π (x a))

include agrees

theorem ref_eval {n : ℕ} (a : Ref A n) (old : Fin n → R) :
    (ref f a).value y (π ∘ old) = π (a.value x old) := by
  cases a with
  | leaf a => exact agrees a
  | gate _ => rfl

theorem program_eval {n : ℕ} (p : Program (Node A) n) :
    (program f p).run (Node.value y) = π ∘ p.run (Node.value x) := by
  induction p with
  | empty => funext i; exact i.elim0
  | @push n old g ih =>
    funext i
    cases i using Fin.cases with
    | succ i => exact congrFun ih i
    | zero =>
      change g.op.value ((ref f g.left).value y ((program f old).run (Node.value y)))
        ((ref f g.right).value y ((program f old).run (Node.value y))) =
        π (g.op.value (g.left.value x (old.run (Node.value x))) (g.right.value x (old.run (Node.value x))))
      rw [ih,ref_eval π f x y agrees,ref_eval π f x y agrees]
      cases g.op <;> simp only [Binary.value,map_add,map_sub,map_mul]

theorem output {n : ℕ} (p : Program (Node A) n) (a : Ref A n) :
    (ref f a).value y ((program f p).run (Node.value y)) =
      π (a.value x (p.run (Node.value x))) := by
  rw [program_eval π f x y agrees,ref_eval π f x y agrees]

#print axioms program_eval
#print axioms output

end Paper7.BalancedFactors.LeafTransport
