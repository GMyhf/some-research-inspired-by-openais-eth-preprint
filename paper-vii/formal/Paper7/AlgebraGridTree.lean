import Paper7.AlgebraTreeDescent
import Paper7.AlgebraGeometric
import Mathlib.Data.Fintype.Sum

/-! A real edge of a binary tensor tree with balanced leaf counts. The
linear context above that edge produces an actual separation factorization,
with the original bond width as its number of coordinates. -/

namespace Paper7.TreeDescent

open scoped BigOperators

def Shape.Leaf : Shape → Type
  | .leaf _ _ => Unit
  | .join _ l r => l.Leaf ⊕ r.Leaf

instance Shape.leafFintype : (t : Shape) → Fintype t.Leaf
  | .leaf _ _ => inferInstanceAs (Fintype Unit)
  | .join _ l r =>
    letI := l.leafFintype
    letI := r.leafFintype
    inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

def Shape.leaves : Shape → ℕ
  | .leaf _ _ => 1
  | .join _ l r => l.leaves+r.leaves

theorem Shape.card_leaves (t : Shape) : Nat.card t.Leaf = t.leaves := by
  induction t with
  | leaf a w => change Nat.card Unit=1; simp
  | join w l r il ir => change Nat.card (l.Leaf ⊕ r.Leaf)=_; rw [Nat.card_sum,il,ir]; rfl

def Shape.arity : (t : Shape) → t.Leaf → ℕ
  | .leaf a _, _ => a
  | .join _ l _, .inl x => l.arity x
  | .join _ _ r, .inr x => r.arity x

abbrev Shape.Assignment (t : Shape) := (v : t.Leaf) → Fin (t.arity v)

def Shape.pack : (t : Shape) → t.Assignment → t.Index
  | .leaf _ _, z => z ()
  | .join _ l r, z => (l.pack (fun i => z (.inl i)),r.pack (fun i => z (.inr i)))

inductive Path : Shape → Type
  | root (t : Shape) : Path t
  | left {l r : Shape} {w : ℕ} (p : Path l) : Path (.join w l r)
  | right {l r : Shape} {w : ℕ} (p : Path r) : Path (.join w l r)

def Path.branch : {t : Shape} → Path t → Shape
  | _, .root t => t
  | _, .left p => p.branch
  | _, .right p => p.branch

def Path.proper : {t : Shape} → Path t → Prop
  | _, .root _ => False
  | _, .left _ | _, .right _ => True

def Path.side : {t : Shape} → (p : Path t) → t.Leaf → Bool
  | _, .root _, _ => true
  | _, .left p, .inl v => p.side v
  | _, .left _, .inr _ => false
  | _, .right _, .inl _ => false
  | _, .right p, .inr v => p.side v

theorem true_side_card {t : Shape} (p : Path t) :
    Nat.card {v : t.Leaf // p.side v=true} = p.branch.leaves := by
  classical
  rw [← SmallBall.mass_card]
  induction p with
  | root t => simp [SmallBall.mass,SmallBall.mark,Path.side,Path.branch,← t.card_leaves,Nat.card_eq_fintype_card]
  | @left l r w p ih =>
    change (∑ v : l.Leaf ⊕ r.Leaf, SmallBall.mark ((Path.left p (r:=r) (w:=w)).side v = true)) = _
    simp only [Fintype.sum_sum_type,Path.side,Path.branch,Bool.false_eq_true,SmallBall.mark,
      ite_false,Finset.sum_const_zero,add_zero]
    exact ih
  | @right l r w p ih =>
    change (∑ v : l.Leaf ⊕ r.Leaf, SmallBall.mark ((Path.right p (l:=l) (w:=w)).side v = true)) = _
    simp only [Fintype.sum_sum_type,Path.side,Path.branch,Bool.false_eq_true,SmallBall.mark,
      ite_false,Finset.sum_const_zero,zero_add]
    exact ih

private theorem balanced_aux (D : ℕ) (hD : 2≤D) (t : Shape) (ht : D≤3*t.leaves) :
    ∃ p : Path t, D ≤ 3*p.branch.leaves ∧ 3*p.branch.leaves ≤ 2*D := by
  induction t with
  | leaf a w =>
    refine ⟨.root _,ht,?_⟩
    change 3*1≤2*D
    omega
  | join w l r il ir =>
    by_cases hu : 3*(Shape.join w l r).leaves≤2*D
    · exact ⟨.root _,ht,hu⟩
    change ¬3*(l.leaves+r.leaves)≤2*D at hu
    by_cases h : l.leaves≤r.leaves
    · obtain ⟨p,hl,hd⟩ := ir (by omega)
      exact ⟨.right p,hl,hd⟩
    · obtain ⟨p,hl,hd⟩ := il (by omega)
      exact ⟨.left p,hl,hd⟩

theorem balanced_path (t : Shape) (hD : 2≤t.leaves) :
    ∃ p : Path t, p.proper ∧ ∀ b : Bool, t.leaves ≤ 3*Nat.card {v : t.Leaf // p.side v=b} := by
  classical
  obtain ⟨p,hi,lo⟩ := balanced_aux t.leaves hD t (by omega)
  refine ⟨p,?_,?_⟩
  · cases p with
    | root t => change 3*t.leaves≤2*t.leaves at lo; omega
    | left _ => trivial
    | right _ => trivial
  · intro b
    cases b with
    | true => simpa only [true_side_card] using hi
    | false =>
      have he : Nat.card {v : t.Leaf // p.side v=false} = t.leaves-p.branch.leaves := by
        rw [← true_side_card,← t.card_leaves,Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        simpa using Fintype.card_subtype_compl (fun v : t.Leaf => p.side v=true)
      rw [he]
      omega

private theorem linear_coordinates {F : Type*} [CommRing F] {w : ℕ}
    (f : (Fin w → F) →ₗ[F] F) (v : Fin w → F) :
    f v = ∑ i, v i*f (Pi.single i 1) := by
  classical
  have he : v= ∑ i, v i • (Pi.single i (1:F) : Fin w → F) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [he]
  simp [map_sum]

/-- All data outside the selected subtree can jointly depend on the
column input. The resulting root scalar has a real width-many separated
sum over the states of this particular bond. -/
theorem path_factor {F X Y : Type*} [CommRing F] (x₀ : X) (y₀ : Y)
    {t : Shape} (p : Path t) (d : t.Tables F) (g : X → Y → t.Assignment)
    (a : Y → (Fin t.width → F) →ₗ[F] F)
    (inside : ∀ x y v, p.side v=true → g x y v=g x y₀ v)
    (outside : ∀ x y v, p.side v=false → g x y v=g x₀ y v) :
    ∃ (L : X → Fin p.branch.width → F) (B : Fin p.branch.width → Y → F),
      ∀ x y, a y (state t d (t.pack (g x y))) = ∑ j, L x j*B j y := by
  classical
  induction p with
  | root t =>
    refine ⟨fun x => state t d (t.pack (g x y₀)),fun j y => a y (Pi.single j 1),?_⟩
    intro x y
    have hx : g x y=g x y₀ := funext (fun v => inside x y v rfl)
    rw [hx]
    exact linear_coordinates _ _
  | @left l r w p ih =>
    let gl x y : l.Assignment := fun v => g x y (.inl v)
    let gr x y : r.Assignment := fun v => g x y (.inr v)
    have hr x y : gr x y=gr x₀ y := funext (fun v => outside x y (.inr v) rfl)
    let b y := (a y).comp ((tensorMap d.2.2).flip (state r d.2.1 (r.pack (gr x₀ y))))
    obtain ⟨L,B,h⟩ := ih d.1 gl b (fun x y v hv => inside x y (.inl v) hv)
      (fun x y v hv => outside x y (.inl v) hv)
    refine ⟨L,B,fun x y => ?_⟩
    change a y (tensorValue d.2.2 (state l d.1 (l.pack (gl x y))) (state r d.2.1 (r.pack (gr x y)))) = _
    rw [hr]
    exact h x y
  | @right l r w p ih =>
    let gl x y : l.Assignment := fun v => g x y (.inl v)
    let gr x y : r.Assignment := fun v => g x y (.inr v)
    have hl x y : gl x y=gl x₀ y := funext (fun v => outside x y (.inl v) rfl)
    let b y := (a y).comp ((tensorMap d.2.2) (state l d.1 (l.pack (gl x₀ y))))
    obtain ⟨L,B,h⟩ := ih d.2.1 gr b (fun x y v hv => inside x y (.inr v) hv)
      (fun x y v hv => outside x y (.inr v) hv)
    refine ⟨L,B,fun x y => ?_⟩
    change a y (tensorValue d.2.2 (state l d.1 (l.pack (gl x y))) (state r d.2.1 (r.pack (gr x y)))) = _
    rw [hl]
    exact h x y

#print axioms Shape.card_leaves
#print axioms true_side_card
#print axioms balanced_path
#print axioms path_factor

end Paper7.TreeDescent
