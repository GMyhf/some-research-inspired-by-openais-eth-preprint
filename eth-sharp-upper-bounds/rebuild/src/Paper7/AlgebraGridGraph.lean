import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push

/-! Independent-edge equality tensors. Every vertex slot is the tuple
of labels on its actual incident ends. A flattening separates the local
inputs by the vertices' colors. Both the identity restriction and the
outer-product expansion are obtained from the crossing-edge labels. -/

namespace Paper7.GraphTensor

open scoped BigOperators

variable {V E : Type*} (endpt : E → Bool → V) (Label : E → Type*)

/-- A vertex only receives the labels of the half-edges incident to it. -/
abbrev Slot (v : V) := (e : E) → (b : Bool) → endpt e b=v → Label e
abbrev Slots := (v : V) → Slot endpt Label v
abbrev Side (c : V → Bool) (s : Bool) := (e : E) → (b : Bool) → c (endpt e b)=s → Label e
abbrev Across (c : V → Bool) := {e : E // c (endpt e false) ≠ c (endpt e true)}
abbrev Tag (c : V → Bool) := (e : Across endpt c) → Label e.1

def assemble (c : V → Bool) (x : Side endpt Label c true) (y : Side endpt Label c false) :
    Slots endpt Label := fun _ e b _ =>
  if h : c (endpt e b)=true then x e b h else y e b (by simpa using h)

def Consistent (z : Slots endpt Label) : Prop :=
  ∀ e, z (endpt e false) e false rfl = z (endpt e true) e true rfl

noncomputable def value (F : Type*) [Zero F] [One F] (z : Slots endpt Label) : F :=
  @ite F (Consistent endpt Label z) (Classical.propDecidable _) 1 0

def sideGood (c : V → Bool) (s : Bool) (x : Side endpt Label c s) : Prop :=
  ∀ e (a : c (endpt e false)=s) (b : c (endpt e true)=s), x e false a=x e true b

private theorem other_bool {a b s : Bool} (hab : a≠b) (ha : a≠s) : b=s := by
  cases a <;> cases b <;> cases s <;> simp_all

def sideTag (c : V → Bool) (s : Bool) (x : Side endpt Label c s) : Tag endpt Label c :=
  fun e => if h : c (endpt e.1 false)=s then x e.1 false h else x e.1 true (other_bool e.2 h)

theorem consistent_assemble (c : V → Bool) (x : Side endpt Label c true) (y : Side endpt Label c false) :
    Consistent endpt Label (assemble endpt Label c x y) ↔
      sideGood endpt Label c true x ∧ sideGood endpt Label c false y ∧
      sideTag endpt Label c true x = sideTag endpt Label c false y := by
  constructor
  · intro h
    refine ⟨fun e a b => ?_,fun e a b => ?_,?_⟩
    · simpa only [assemble,a,b,dif_pos] using h e
    · simpa [assemble,a,b] using h e
    · funext ⟨e,he⟩
      by_cases h0 : c (endpt e false)=true
      · have h1 : c (endpt e true)=false := by
          apply Bool.eq_false_iff.mpr
          exact fun hh => he (h0.trans hh.symm)
        simpa [sideTag,assemble,h0,h1] using h e
      · have h0f : c (endpt e false)=false := by simpa using h0
        have h1 : c (endpt e true)=true := other_bool he h0
        simpa [sideTag,assemble,h0f,h1] using (h e).symm
  · rintro ⟨hx,hy,ht⟩ e
    cases h0 : c (endpt e false) <;> cases h1 : c (endpt e true)
    · simpa [assemble,h0,h1] using hy e h0 h1
    · have h := congrFun ht (⟨e,by simp [h0,h1]⟩ : Across endpt c)
      simpa [assemble,sideTag,h0,h1] using h.symm
    · have h := congrFun ht (⟨e,by simp [h0,h1]⟩ : Across endpt c)
      simpa [assemble,sideTag,h0,h1] using h
    · simpa [assemble,h0,h1] using hx e h0 h1

noncomputable def flatten (F : Type*) [Zero F] [One F] (c : V → Bool) :
    Matrix (Side endpt Label c true) (Side endpt Label c false) F :=
  fun x y => value endpt Label F (assemble endpt Label c x y)

def marker (c : V → Bool) (base : ∀e, Label e) (s : Bool) (t : Tag endpt Label c) :
    Side endpt Label c s := fun e _ _ =>
  if h : c (endpt e false)≠c (endpt e true) then t ⟨e,h⟩ else base e

private theorem marker_tag (c : V → Bool) (base : ∀e, Label e) (s : Bool) (t : Tag endpt Label c) :
    sideTag endpt Label c s (marker endpt Label c base s t) = t := by
  funext i
  have hm (b) (hb) : marker endpt Label c base s t i.1 b hb = t i := dif_pos i.2
  by_cases h : c (endpt i.1 false)=s
  · rw [sideTag,dif_pos h]; exact hm _ _
  · rw [sideTag,dif_neg h]; exact hm _ _

theorem flatten_marker (F : Type*) [Field F] (c : V → Bool) (base : ∀e, Label e)
    [DecidableEq (Tag endpt Label c)] (s t : Tag endpt Label c) :
    flatten endpt Label F c (marker endpt Label c base true s)
      (marker endpt Label c base false t) = if s=t then 1 else 0 := by
  classical
  have hg (b) (u : Tag endpt Label c) : sideGood endpt Label c b (marker endpt Label c base b u) :=
    fun _ _ _ => rfl
  simp only [flatten,value,consistent_assemble,marker_tag,hg,true_and]

theorem rank_restrict {F I J H : Type*} [Field F] [Fintype I] [Fintype J] [Fintype H]
    (M : Matrix I J F) (r : H → I) (c : H → J) : (M.submatrix r c).rank ≤ M.rank := by
  let A := M.submatrix r (Equiv.refl J)
  have h₁ : A.rank ≤ M.rank := Matrix.rank_submatrix_le r (Equiv.refl J) M
  have h₂ := Matrix.rank_submatrix_le c (Equiv.refl H) A.transpose
  have hM : (M.submatrix r c).transpose = A.transpose.submatrix c (Equiv.refl H) := rfl
  rw [← hM,Matrix.rank_transpose,Matrix.rank_transpose] at h₂
  exact h₂.trans h₁

noncomputable instance sideFintype [Fintype E] [∀e,Fintype (Label e)] (c : V → Bool) (s : Bool) :
    Fintype (Side endpt Label c s) := by
  classical
  unfold Side
  infer_instance

/-- Rank of the actual flattening in every characteristic, with arbitrary
finite nonempty alphabets independently chosen on every individual edge. -/
theorem flatten_rank (F : Type*) [Field F] [Fintype V] [Fintype E] [∀e,Fintype (Label e)]
    [∀e,Nonempty (Label e)] (c : V → Bool) [DecidableEq V] :
    (flatten endpt Label F c).rank = ∏ e : Across endpt c, Fintype.card (Label e.1) := by
  classical
  let A := Tag endpt Label c
  let M := flatten endpt Label F c
  let base (e : E) := Classical.choice (inferInstance : Nonempty (Label e))
  have he : Fintype.card A = ∏ e : Across endpt c, Fintype.card (Label e.1) := Fintype.card_pi
  rw [← he]
  apply le_antisymm
  · let L : Matrix (Side endpt Label c true) A F := fun x a =>
      if sideGood endpt Label c true x ∧ sideTag endpt Label c true x=a then 1 else 0
    let B : Matrix A (Side endpt Label c false) F := fun a y =>
      if sideGood endpt Label c false y ∧ a=sideTag endpt Label c false y then 1 else 0
    have hM : M=L*B := by
      ext x y
      by_cases hx : sideGood endpt Label c true x <;> by_cases hy : sideGood endpt Label c false y <;>
        simp [M,flatten,value,consistent_assemble,Matrix.mul_apply,L,B,hx,hy]
      exact (Fintype.sum_ite_eq' (sideTag endpt Label c false y)
        (fun a : A => if sideTag endpt Label c true x=a then (1:F) else 0)).symm
    change M.rank ≤ Fintype.card A
    rw [hM]
    exact (Matrix.rank_mul_le_left L B).trans L.rank_le_card_width
  · let r := marker endpt Label c base true
    let s := marker endpt Label c base false
    have hi : M.submatrix r s = (1 : Matrix A A F) := by
      ext i j
      rw [Matrix.one_apply]
      exact flatten_marker endpt Label F c base i j
    have h := rank_restrict M r s
    rw [hi,Matrix.rank_one] at h
    exact h

#print axioms consistent_assemble
#print axioms flatten_marker
#print axioms flatten_rank

end Paper7.GraphTensor
