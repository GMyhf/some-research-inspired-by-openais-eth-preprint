import Paper7.NativeBarrierHardPinComb

/-! The exact Appendix D equality comb, with a literal pair attached to
one original equality tensor. The degree-one tensor is included; the
degree-zero variable has its separate sum of the two literal weights. -/

namespace Paper7.NativeHardPins.Comb
open scoped BigOperators
variable {R : Type} [CommRing R]

def anchor : (d : ℕ) → Fin (nodes d) → Fin d
  | 0,q => q.elim0
  | 1,_ => 0
  | 2,_ => 0
  | _+3,q => middle q

theorem anchor_at (d : ℕ) (q : Fin (nodes d)) : external d (anchor d q)=q := by
  match d with
  | 0 => exact q.elim0
  | 1 => exact Subsingleton.elim (α:=Fin 1) _ _
  | 2 => exact Subsingleton.elim (α:=Fin 1) _ _
  | k+3 => exact middle_at q

theorem nodes_positive (d : ℕ) (positive : 0<d) : 0<nodes d := by
  match d with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | k+3 => change 0<k+1;omega

def root (d : ℕ) (positive : 0<d) : Fin (nodes d) := ⟨0,nodes_positive d positive⟩

noncomputable def weighted (d : ℕ) (U : Bool→R) (q : Fin (nodes d)) (s : Edge d→Bool) : R := by
  classical
  exact   (if q.val=0 then U (s (.inl (anchor d q))) else 1)*
    (if EqualAt d q s then 1 else 0)

theorem weights_product (d : ℕ) (positive : 0<d) (U : Bool→R) (s : Edge d→Bool) :
    (∏q:Fin (nodes d),if q.val=0 then U (s (.inl (anchor d q))) else 1)=
      U (s (.inl (anchor d (root d positive)))) := by
  classical
  rw [Finset.prod_eq_single (root d positive)]
  · simp [root]
  · intro q _ ne
    apply if_neg
    intro zero
    exact ne (Fin.ext zero)
  · simp

theorem root_sum (d : ℕ) :
    (∑q:Fin (nodes d),if q.val=0 then (1:ℕ) else 0)=if d=0 then 0 else 1 := by
  classical
  by_cases zero : d=0
  · subst d;simp [nodes]
  · rw [if_neg zero,Finset.sum_eq_single (root d (Nat.pos_of_ne_zero zero))]
    · simp [root]
    · intro q _ ne
      apply if_neg
      intro eq
      exact ne (Fin.ext eq)
    · simp

theorem weighted_branch (d : ℕ) (U : Bool→R) (s : Edge d→Bool) :
    (∑b:Bool,if ∀i,s i=b then U b else 0)=
      (if d=0 then U false+U true else 1)*(∏q,weighted d U q s) := by
  classical
  by_cases zero : d=0
  · subst d
    simp [nodes,weighted,add_comm]
  · have positive := Nat.pos_of_ne_zero zero
    rw [if_neg zero,one_mul]
    simp only [weighted,Finset.prod_mul_distrib,Fintype.prod_boole,equal_iff]
    rw [weights_product d positive]
    by_cases common : Common s
    · obtain ⟨b,hb⟩ := common
      rw [if_pos (show Common s from ⟨b,hb⟩),mul_one,hb,Finset.sum_eq_single b]
      · exact if_pos hb
      · intro c _ ne
        apply if_neg
        intro hc
        have same := (hc (.inl ⟨0,positive⟩)).symm.trans (hb (.inl ⟨0,positive⟩))
        exact ne same
      · simp
    · rw [if_neg common,mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun h=>common ⟨b,h⟩)

/-- Fixing the common boundary value has exactly one internal extension;
the weight is attached once, irrespective of the number of copies. -/
theorem marked_unique (d : ℕ) (i : Fin d) (b : Bool) :
    ∃!s : Edge d→Bool, (∀q,EqualAt d q s) ∧ s (.inl i)=b := by
  refine ⟨fun _=>b,(pin i b _).mpr (fun _=>rfl),?_⟩
  intro s h
  funext j
  exact (pin i b s).mp h j

end Paper7.NativeHardPins.Comb
#print axioms Paper7.NativeHardPins.Comb.weighted_branch
#print axioms Paper7.NativeHardPins.Comb.marked_unique
