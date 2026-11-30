import Paper7.AlgebraMaskRank
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! Unit spectra: the exact compressed mask count by a slack coordinate,
and the literal Boolean intersection readout and its attained rank. -/

namespace Paper7.MaskRank

open DistributedBit
open scoped BigOperators Matrix

abbrev Comp (r d : ℕ) := {f : Fin r→ℕ // (∑ i,f i)≤d}
abbrev ExactComp (r d : ℕ) := {f : Fin r→ℕ // (∑ i,f i)=d}

private def slackEquiv (r d : ℕ) : Comp r d ≃ ExactComp (r+1) d where
  toFun f := ⟨Fin.cons (d-∑i,f.val i) f.val,by rw [Fin.sum_univ_succ]; simp; omega⟩
  invFun v := ⟨fun i => v.val i.succ,by change (∑i : Fin r,v.val i.succ)≤d; have h := v.2; rw [Fin.sum_univ_succ] at h; omega⟩
  left_inv _ := by apply Subtype.ext; funext; simp
  right_inv v := by
    apply Subtype.ext; funext i; cases i using Fin.cases with
    | zero => change d-(∑i : Fin r,v.val i.succ)=v.val 0; have hh := v.2; rw [Fin.sum_univ_succ] at hh; omega
    | succ => rfl

theorem comp_card (r d : ℕ) : Nat.card (Comp r d)=(r+d).choose d := by
  rw [Nat.card_congr (slackEquiv r d),←Nat.card_congr (Sym.equivNatSumOfFintype (Fin (r+1)) d),
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]
  congr 1; omega

private def totalMask (r P d : ℕ) := {a : Mask r P // cost (fun _ => 0) a≤d}

private def compWords {r P d : ℕ} (hd : d<2^P) (f : Comp r d) : Words r P :=
  fun i => ⟨f.1 i,lt_of_le_of_lt ((Finset.single_le_sum (fun k _ => Nat.zero_le (f.1 k))
    (Finset.mem_univ i)).trans f.2) hd⟩

private noncomputable def lowEquiv {r P d : ℕ} (hd : d<2^P) : totalMask r P d ≃ Comp r d where
  toFun a := ⟨numeric a.1,by simpa [cost_eq] using a.2⟩
  invFun f := ⟨digits (compWords hd f),by simpa only [cost_eq,numeric_digits,pow_zero,one_mul] using f.2⟩
  left_inv a := by
    apply Subtype.ext
    obtain ⟨u,hu⟩ := (digitEquiv r P).surjective a.1
    change digits u=a.1 at hu
    let f : Comp r d := ⟨numeric a.1,by simpa [cost_eq] using a.2⟩
    change digits (compWords hd f)=a.1
    calc
      _=digits u := by
        apply congrArg (fun v : Words r P => digits v); funext i; apply Fin.ext
        change numeric a.1 i=(u i).val
        rw [←hu,numeric_digits]
      _=_ := hu
  right_inv f := by apply Subtype.ext; funext i; exact numeric_digits _ _

theorem unit_mask_card {r P d : ℕ} (hd : d<2^P) :
    Nat.card {a : Mask r P // admissible (fun _ => 0) d a}=(r+d).choose d-1 := by
  classical
  let S := totalMask r P d
  letI : Fintype S := inferInstanceAs (Fintype {a : Mask r P // cost (fun _ => 0) a≤d})
  let z : S := ⟨∅,by simp [cost]⟩
  let e : {a : Mask r P // admissible (fun _ => 0) d a} ≃ {a : S // a≠z} :=
    { toFun := fun a => ⟨⟨a.1,a.2.2⟩,fun he => a.2.1 (congrArg Subtype.val he)⟩
      invFun := fun a => ⟨a.1.1,fun hz => a.2 (Subtype.ext hz),a.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hc : Fintype.card S=(r+d).choose d := (Nat.card_eq_fintype_card.symm.trans
    ((Nat.card_congr (lowEquiv (r:=r) hd)).trans (comp_card r d)))
  simp [hc]

def booleanTable (r d : ℕ) : Matrix (Finset (Fin r)) (Finset (Fin r)) F₂ :=
  fun x y => ((x∩y).card.choose d : ℕ)

theorem boolean_rank (r d : ℕ) : (booleanTable r d).rank=r.choose d := by
  classical
  let L := GeometricBudget.incidence (I:=Fin r) F₂ d
  have hf : booleanTable r d=L*Lᵀ := by
    ext x y
    let T := {S : Finset (Fin r) // S.card=d}
    let f := Finset.univ.filter (fun z : T => z.1 ⊆ x∩y)
    have e : {z : T // z∈f} ≃ ↑((x∩y).powersetCard d) :=
      { toFun := fun z => ⟨z.1.1,Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp z.2).2,z.1.2⟩⟩
        invFun := fun z => ⟨⟨z.1,(Finset.mem_powersetCard.mp z.2).2⟩,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_powersetCard.mp z.2).1⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hm : f.card=(x∩y).card.choose d := by
      simpa only [Fintype.card_coe,Finset.card_powersetCard] using Fintype.card_congr e
    have ht (z : T) : L x z*(Lᵀ z y)=(if z.1⊆x∩y then 1 else 0 : F₂) := by
      by_cases hx : z.1⊆x <;> by_cases hy : z.1⊆y <;> simp [L,GeometricBudget.incidence,hx,hy,Finset.subset_inter_iff]
    rw [Matrix.mul_apply]
    simp only [booleanTable,ht,←Finset.sum_filter,Finset.sum_const,nsmul_one]
    exact congrArg (fun t : ℕ => (t:F₂)) hm.symm
  rw [hf,GeometricBudget.intersection_kernel_rank,Fintype.card_finset_len,Fintype.card_fin]

def bitsWord {r P : ℕ} (hP : 0<P) (x : Finset (Fin r)) : Words r P :=
  fun i => if i∈x then ⟨1,Nat.one_lt_two_pow hP.ne'⟩ else 0

theorem bit_restriction {r P j : ℕ} (hj : j<P) :
    (rawTable (r:=r) (P:=P) (fun _ => 0) j).submatrix (bitsWord (by omega)) (bitsWord (by omega)) =
      booleanTable r (2^j) := by
  classical
  ext x y
  have he : DistributedBit.count (fun _ => 0) (bitsWord (P:=P) (by omega) x) (bitsWord (P:=P) (by omega) y)=(x∩y).card := by
    have ht (i : Fin r) : 2^(0:ℕ)*(bitsWord (P:=P) (by omega) x i).val*(bitsWord (P:=P) (by omega) y i).val=
        if i∈x∩y then 1 else 0 := by by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [bitsWord,hx,hy]
    simp only [DistributedBit.count,ht,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
  change (((DistributedBit.count _ _ _).testBit j).toNat:F₂)=_
  rw [he]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Paper7.FinitePrecision.choose_power_two_digit _ _).symm

theorem unit_bounds {r P j : ℕ} (hj : j<P) :
    r.choose (2^j) ≤ (rawTable (r:=r) (P:=P) (fun _ => 0) j).rank ∧
      (rawTable (r:=r) (P:=P) (fun _ => 0) j).rank ≤ (r+2^j).choose (2^j)-1 := by
  constructor
  · have hh := Paper7.GraphTensor.rank_restrict (rawTable (r:=r) (P:=P) (fun _ => 0) j)
      (bitsWord (by omega)) (bitsWord (by omega))
    rwa [bit_restriction hj,boolean_rank] at hh
  · rw [raw_rank]
    exact (mask_bound _ _).trans (unit_mask_card (Nat.pow_lt_pow_right (by decide) hj)).le

#print axioms unit_mask_card
#print axioms boolean_rank
#print axioms bit_restriction
#print axioms unit_bounds

end Paper7.MaskRank
