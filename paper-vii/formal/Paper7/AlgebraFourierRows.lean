import Paper7.AlgebraFourierGroup

/-! The count of usable rows is exact, including repeated maximal
coordinate widths. -/

namespace Paper7.FourierGroup

open scoped BigOperators

def multiplicity {r : ℕ} (K : ℕ) (l : Fin r→ℕ) := (Finset.univ.filter (fun i => l i=K)).card

noncomputable def goodRows {r : ℕ} (K : ℕ) (l : Fin r→ℕ) : Finset (Group l) := by
  classical
  exact Finset.univ.filter (good K l)

@[simp] theorem mem_goodRows {r : ℕ} (K : ℕ) (l : Fin r→ℕ) (u : Group l) :
    u∈goodRows K l ↔ good K l u := by classical simp [goodRows]

private def evenEquiv (j : ℕ) : {z : Word (j+1) // z.val%2=0} ≃ Fin (2^j) where
  toFun z := ⟨z.1.val/2,by
    have h := ZMod.val_lt z.1
    have he := pow_succ (2:ℕ) j
    omega⟩
  invFun a := ⟨(2*a.val:ℕ),by
    have h : 2*a.val<2^(j+1) := by rw [pow_succ]; omega
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]; omega⟩
  left_inv z := by
    apply Subtype.ext; change ((2*(z.1.val/2):ℕ):Word (j+1))=z.1
    rw [show 2*(z.1.val/2)=z.1.val by omega,ZMod.natCast_zmod_val]
  right_inv a := by
    apply Fin.ext
    have h : 2*a.val<2^(j+1) := by rw [pow_succ]; omega
    change ((2*a.val:ℕ):Word (j+1)).val/2=a.val
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]; omega

private theorem coord_card (l j : ℕ) :
    Nat.card {z : Word l // l=j+1 → z.val%2=0}*(if l=j+1 then 2 else 1)=2^l := by
  by_cases e : l=j+1
  · subst l
    let E : {z : Word (j+1) // j+1=j+1 → z.val%2=0} ≃ {z : Word (j+1) // z.val%2=0} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    rw [if_pos rfl,Nat.card_congr (E.trans (evenEquiv j)),Nat.card_fin,pow_succ]
  · let E : {z : Word l // l=j+1 → z.val%2=0} ≃ Word l :=
      Equiv.subtypeUnivEquiv (by simp [e])
    rw [if_neg e,mul_one,Nat.card_congr E,Nat.card_eq_fintype_card,ZMod.card]

theorem good_card {r : ℕ} (j : ℕ) (l : Fin r→ℕ) :
    (goodRows (j+1) l).card*2^(multiplicity (j+1) l) =
      Fintype.card (Group l)*(2^(multiplicity (j+1) l)-1) := by
  classical
  let P (i : Fin r) (z : Word (l i)) := l i=j+1 → z.val%2=0
  have hn (u : Group l) : ¬good (j+1) l u ↔ ∀i,P i (u i) := by
    simp only [good,not_exists,not_and]
    constructor
    · intro h i hi
      exact (Nat.mod_two_eq_zero_or_one (u i).val).resolve_right (h i hi)
    · intro h i hi; have := h i hi; omega
  let E : {u : Group l // ¬good (j+1) l u} ≃ ((i : Fin r)→{z : Word (l i) // P i z}) :=
    { toFun := fun u i => ⟨u.1 i,(hn u.1).mp u.2 i⟩
      invFun := fun f => ⟨(fun i => (f i).1),(hn _).mpr (fun i => (f i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : (∏i,if l i=j+1 then (2:ℕ) else 1)=2^(multiplicity (j+1) l) := by
    rw [←Finset.prod_filter]; simp [multiplicity]
  have hb : Nat.card {u : Group l // ¬good (j+1) l u}*2^(multiplicity (j+1) l)=
      Fintype.card (Group l) := by
    rw [Nat.card_congr E,Nat.card_pi,←hm,←Finset.prod_mul_distrib,group_card,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _ => coord_card (l i) j)
  have hc := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (good (j+1) l)
  change (goodRows (j+1) l).card+_= _ at hc
  rw [← Fintype.card_subtype,←Nat.card_eq_fintype_card,Finset.card_univ] at hc
  have he := congrArg (fun x => x*2^(multiplicity (j+1) l)) hc
  simp only [Nat.add_mul,hb] at he
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem multiplicity_pos {r K : ℕ} {l : Fin r→ℕ} (h : ∃i,l i=K) : 0<multiplicity K l := by
  obtain ⟨i,hi⟩ := h
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

#print axioms good_card
#print axioms multiplicity_pos

end Paper7.FourierGroup
