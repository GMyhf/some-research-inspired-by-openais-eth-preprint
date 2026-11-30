import Paper7.GlobalPowerPrelude
import Paper7.GlobalPowerSubstitution

/-! Append the original binary DAG to the shared squaring prelude.
Every original operation occurs exactly once, with the same operation
and scalar leaves. All original register values have named target wires.
-/
namespace Paper7.GlobalPower
open SharedCircuit BalancedFactors MvPolynomial

variable {m n : ℕ} {R S : Type} [CommRing S]

structure Pack (m : ℕ) (R : Type) (n : ℕ) where
  state : Prelude m R
  keep : Fin n → Fin state.size

def Pack.ref (p : Pack m R n) : Ref (Leaves m R) n → Ref (Leaves m R) p.state.size
  | .leaf (.inl i) => p.state.inputs i
  | .leaf (.inr r) => .leaf (.inr r)
  | .gate i => .gate (p.keep i)

def Pack.append (p : Pack m R n) (g : Node (Leaves m R) n) : Pack m R (n+1) where
  state := ⟨p.state.size+1, p.state.body.push ⟨g.op,p.ref g.left,p.ref g.right⟩,
    fun i => liftRef (p.state.inputs i)⟩
  keep := Fin.cases 0 (fun i => (p.keep i).succ)

def append (seed : Prelude m R) : {n : ℕ} → Program (Node (Leaves m R)) n → Pack m R n
  | _,.empty => ⟨seed,Fin.elim0⟩
  | _,.push p g => (append seed p).append g

theorem append_size (seed : Prelude m R) (p : Program (Node (Leaves m R)) n) :
    (append seed p).state.size = seed.size+n := by
  induction p with
  | empty => simp [append]
  | push p g ih => change (append seed p).state.size+1 = _; rw [ih]; omega

theorem Pack.ref_value (p : Pack m R n) (r : Ref (Leaves m R) n)
    (x : Fin m → S) (f : R → S) :
    (p.ref r).value (Sum.elim x f) (p.state.body.run (Node.value (Sum.elim x f))) =
      r.value (Sum.elim (p.state.values x f) f)
        (fun i => p.state.body.run (Node.value (Sum.elim x f)) (p.keep i)) := by
  rcases r with (i|r)|i <;> rfl

theorem Pack.append_inputs (p : Pack m R n) (g : Node (Leaves m R) n)
    (x : Fin m → S) (f : R → S) : (p.append g).state.values x f = p.state.values x f := by
  funext i
  exact lift_value ..

theorem append_values (seed : Prelude m R) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → S) (f : R → S) :
    (append seed p).state.values x f = seed.values x f ∧
    ∀ i, (append seed p).state.body.run (Node.value (Sum.elim x f)) ((append seed p).keep i) =
      p.run (Node.value (Sum.elim (seed.values x f) f)) i := by
  induction p with
  | empty => exact ⟨rfl,fun i => i.elim0⟩
  | push p g ih =>
    constructor
    · exact (Pack.append_inputs (append seed p) g x f).trans ih.1
    · intro i
      refine Fin.cases ?_ (fun j => ih.2 j) i
      change g.op.value ((append seed p).ref g.left |>.value _ _)
        ((append seed p).ref g.right |>.value _ _) = _
      rw [Pack.ref_value, Pack.ref_value, ih.1]
      have old := funext ih.2
      rw [old]
      rfl

def transform (b : ℕ) (p : Program (Node (Leaves m R)) n) : Pack m R n :=
  append (prelude m b R) p

theorem transformed_size (b : ℕ) (p : Program (Node (Leaves m R)) n) :
    (transform b p).state.size = n+m*b := by
  rw [transform, append_size, prelude_size, Nat.add_comm]

theorem transformed_values (b : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → S) (f : R → S) (i : Fin n) :
    (transform b p).state.body.run (Node.value (Sum.elim x f)) ((transform b p).keep i) =
      p.run (Node.value (Sum.elim (fun j => (x j)^(2^b)) f)) i := by
  have h := (append_values (prelude m b R) p x f).2 i
  have e : (prelude m b R).values x f = fun j => (x j)^(2^b) := funext (prelude_value m b x f)
  simpa only [e] using h

theorem boolean_registers [CommRing R] (b : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → Bool) (i : Fin n) :
    (transform b p).state.body.run (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id))
      ((transform b p).keep i) =
      p.run (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id)) i := by
  rw [transformed_values]
  simp_rw [boolean_power]

theorem Ref.natural {A T : Type} [CommRing T] (φ : S →+* T) (leaf : A → S)
    (old : Fin n → S) (r : BalancedFactors.Ref A n) :
    φ (r.value leaf old) = r.value (φ ∘ leaf) (φ ∘ old) := by
  cases r <;> rfl

theorem Node.natural {A T : Type} [CommRing T] (φ : S →+* T) (leaf : A → S)
    (old : Fin n → S) (g : BalancedFactors.Node A n) :
    φ (g.value leaf old) = g.value (φ ∘ leaf) (φ ∘ old) := by
  unfold BalancedFactors.Node.value
  rw [← Ref.natural, ← Ref.natural]
  cases g.op <;> simp [Binary.value]

theorem run_natural {A T : Type} [CommRing T] (φ : S →+* T) (leaf : A → S)
    (p : Program (BalancedFactors.Node A) n) (i : Fin n) :
    φ (p.run (BalancedFactors.Node.value leaf) i) =
      p.run (BalancedFactors.Node.value (φ ∘ leaf)) i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    change φ (g.value leaf (p.run (BalancedFactors.Node.value leaf))) = _
    rw [Node.natural]
    have eq : φ ∘ p.run (BalancedFactors.Node.value leaf) =
        p.run (BalancedFactors.Node.value (φ ∘ leaf)) := funext ih
    rw [eq]
    rfl

noncomputable def polynomial [CommRing R] (p : Program (Node (Leaves m R)) n) (i : Fin n) :
    MvPolynomial (Fin m) R := p.run (Node.value (Sum.elim X C)) i

theorem transformed_polynomial [CommRing R] (b : ℕ) (p : Program (Node (Leaves m R)) n) (i : Fin n) :
    polynomial (transform b p).state.body ((transform b p).keep i) = expand (2^b) (polynomial p i) := by
  rw [polynomial, transformed_values]
  have hn := run_natural (expand (2^b)).toRingHom (Sum.elim (X : Fin m → MvPolynomial (Fin m) R) C) p i
  have inputs : (expand (2^b)).toRingHom ∘ Sum.elim (X : Fin m → MvPolynomial (Fin m) R) C =
      Sum.elim (fun i => X i^(2^b)) C := by
    funext a
    cases a <;> simp
  rw [inputs] at hn
  exact hn.symm

theorem original [CommRing R] (D : ℕ) (p : Program (Node (Leaves m R)) n) :
    (transform (rounds D) p).state.size = n+m*Nat.clog 2 (D+1) ∧
    (∀ (x : Fin m → Bool) (i : Fin n),
      (transform (rounds D) p).state.body.run
        (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id))
        ((transform (rounds D) p).keep i) =
        p.run (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id)) i) ∧
    ∀ i k, 0 < k → k ≤ D →
      homogeneousComponent k (polynomial (transform (rounds D) p).state.body
        ((transform (rounds D) p).keep i)) = 0 := by
  refine ⟨transformed_size _ p, boolean_registers _ p, ?_⟩
  intro i k hk hd
  rw [transformed_polynomial]
  exact killed _ D k hk hd

#print axioms original
end Paper7.GlobalPower
