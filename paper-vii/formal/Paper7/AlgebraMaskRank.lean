import Paper7.AlgebraMaskCutoff
import Paper7.AlgebraGridGraph
import GeometricBudget

/-! G3. The double-submask formula is the exact rank of the literal
universal bit table. Finite test tables factor through that universal
table, which attains the bound with exactly the prescribed profile. -/

namespace Paper7.MaskRank

open scoped BigOperators Matrix
open DistributedBit Filtered

private theorem strip_rank {I : Type*} [Fintype I] (M : Matrix I I F₂) (S : I→Prop) [DecidablePred S]
    (support : ∀i j, ¬S i ∨ ¬S j → M i j=0) :
    M.rank=(M.submatrix (Subtype.val : Subtype S→I) (Subtype.val : Subtype S→I)).rank := by
  classical
  let T := Subtype S
  let B : Matrix T T F₂ := M.submatrix Subtype.val Subtype.val
  let L : Matrix I T F₂ := fun i z => if i=z.1 then 1 else 0
  have hL (i : I) (j : T) : (L*B) i j=if hi : S i then M i j.1 else 0 := by
    by_cases hi : S i
    · have hx (z : T) : i=z.1 ↔ z=⟨i,hi⟩ := ⟨fun he => Subtype.ext he.symm,fun he => (congrArg Subtype.val he).symm⟩
      simp [Matrix.mul_apply,L,ite_mul,hx,hi,B]
      exact Fintype.sum_ite_eq' (⟨i,hi⟩ : T) (fun x => M x.1 j.1)
    · have hx (z : T) : i≠z.1 := fun he => hi (he ▸ z.2)
      simp [Matrix.mul_apply,L,hx,hi]
  have hM : M=L*B*Lᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : S i
    · by_cases hj : S j
      · have hx (z : T) : j=z.1 ↔ z=⟨j,hj⟩ := ⟨fun he => Subtype.ext he.symm,fun he => (congrArg Subtype.val he).symm⟩
        simp [Matrix.transpose_apply,L,mul_ite,hx,hL,hi]
        exact (Fintype.sum_ite_eq' (⟨j,hj⟩ : T) (fun x => M i x.1)).symm
      · have hx (z : T) : j≠z.1 := fun he => hj (he ▸ z.2)
        simp [Matrix.transpose_apply,L,hx,support i j (.inr hj)]
    · simp [hL,hi,support i j (.inl hi)]
  apply le_antisymm
  · calc
      _=(L*B*Lᵀ).rank := congrArg Matrix.rank hM
      _≤B.rank := (Matrix.rank_mul_le_left (L*B) Lᵀ).trans (Matrix.rank_mul_le_right L B)
  · exact Paper7.GraphTensor.rank_restrict M Subtype.val Subtype.val

instance {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) : DecidablePred (@admissible r P s d) := fun a => by unfold admissible; infer_instance

def compress {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) :
    Matrix {a : Mask r P // admissible s d a} {a : Mask r P // admissible s d a} F₂ :=
  (transform (universal s d)).submatrix Subtype.val Subtype.val

theorem compress_entry {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (a b : {a : Mask r P // admissible s d a}) :
    compress s d a b=∑x∈a.val.powerset,∑y∈b.val.powerset,((count s x y).choose d : F₂) :=
  transform_formula _ _ _

theorem compressed_rank {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (hd : 0<d) :
    (universal (P:=P) s d).rank=(compress (P:=P) s d).rank := by
  rw [←transform_rank (universal s d)]
  exact strip_rank _ _ (transformed_support s d hd)

theorem numeric_admissible {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (a : Mask r P) :
    admissible s d a ↔ 0<(∑i,2^(s i)*numeric a i) ∧ (∑i,2^(s i)*numeric a i)≤d := by
  rw [←cost_eq]
  have he : 0<cost s a ↔ a≠∅ := by
    constructor
    · rintro hh rfl; simp [cost] at hh
    · intro hh; exact Finset.sum_pos (fun _ _ => Nat.two_pow_pos _) (Finset.nonempty_iff_ne_empty.mpr hh)
  exact and_congr_left' he.symm

def rawTable {r P : ℕ} (s : Fin r→ℕ) (j : ℕ) : Matrix (Words r P) (Words r P) F₂ :=
  fun u v => (answer s j u v).toNat

theorem raw_rank {r P : ℕ} (s : Fin r→ℕ) (j : ℕ) :
    (rawTable (P:=P) s j).rank=(compress (P:=P) s (2^j)).rank := by
  have hf : rawTable (P:=P) s j=(universal s (2^j)).submatrix (digitEquiv r P) (digitEquiv r P) := by
    ext u v; exact bit_is_universal s j _ _
  rw [hf,Matrix.rank_submatrix,compressed_rank s _ (Nat.two_pow_pos _)]

def wordBit {P : ℕ} (j : ℕ) (x : ZMod (2^P)) : F₂ := (x.val.testBit j).toNat

def wordEquiv (P : ℕ) : ZMod (2^P) ≃ Fin (2^P) where
  toFun x := ⟨x.val,ZMod.val_lt x⟩
  invFun x := x.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (by exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))

def vectorsEquiv (r P : ℕ) : (Fin r→ZMod (2^P)) ≃ Words r P := Equiv.piCongrRight (fun _ => wordEquiv P)

theorem actual_universal {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) :
    ((GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i)).map (wordBit j))=
      (rawTable s j).submatrix (vectorsEquiv r P) (vectorsEquiv r P) := by
  ext u v
  let m := DistributedBit.count s (vectorsEquiv r P u) (vectorsEquiv r P v)
  have hh : GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i) u v=(m:ZMod (2^P)) := by
    change (∑i : Fin r,(u i*(2:ZMod (2^P))^s i)*v i)=((∑i,2^(s i)*(u i).val*(v i).val : ℕ) : ZMod (2^P))
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    apply Finset.sum_congr rfl; intro i _; ring
  change wordBit j (GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i) u v)=((m.testBit j).toNat:F₂)
  unfold wordBit
  rw [hh,ZMod.val_natCast,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]

theorem extremal_bound {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P)
    {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X (Fin r) (ZMod (2^P)))
    (B : Matrix (Fin r) Y (ZMod (2^P))) :
    ((A*Matrix.diagonal (fun i => (2:ZMod (2^P))^s i)*B).map (wordBit j)).rank
       ≤ (compress (P:=P) s (2^j)).rank := by
  rw [GeometricBudget.factor_readout,actual_universal s hj,←raw_rank (P:=P) s j]
  let U := rawTable (P:=P) s j
  let rows (x : X) := vectorsEquiv r P (A x)
  let cols (y : Y) := vectorsEquiv r P (fun i => B i y)
  let C := U.submatrix rows (Equiv.refl _)
  have h₁ : C.rank≤U.rank := Matrix.rank_submatrix_le rows (Equiv.refl _) U
  have h₂ := Matrix.rank_submatrix_le cols (Equiv.refl X) C.transpose
  have hT : (U.submatrix rows cols).transpose=C.transpose.submatrix cols (Equiv.refl X) := rfl
  rw [←hT,Matrix.rank_transpose,Matrix.rank_transpose] at h₂
  exact h₂.trans h₁

theorem attained_rank {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) :
    ((GeometricBudget.universal (fun i => (2:ZMod (2^P))^s i)).map (wordBit j)).rank=
      (compress (P:=P) s (2^j)).rank := by
  rw [actual_universal s hj,Matrix.rank_submatrix,raw_rank]

theorem mask_bound {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) :
    (compress (P:=P) s d).rank ≤ Nat.card {a : Mask r P // admissible s d a} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Matrix.rank_le_card_width _

#print axioms compress_entry
#print axioms compressed_rank
#print axioms numeric_admissible
#print axioms raw_rank
#print axioms actual_universal
#print axioms extremal_bound
#print axioms attained_rank
#print axioms mask_bound

end Paper7.MaskRank
