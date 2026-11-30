import Paper7.AlgebraMaskBounds

/-! Actual one-channel universal ranks at bit three. The displayed
binary factorizations have seven directions and include a certified
seven-by-seven invertible minor. -/

namespace Paper7.MaskRank

open DistributedBit
open scoped Matrix

def eightTable : Matrix (Fin 16) (Fin 16) F₂ :=
  fun x y => ((x.val*y.val).testBit 3).toNat

private def basisRow : Fin 7→Fin 16 := ![1,2,3,4,5,6,8]
private def pivotCol : Fin 7→Fin 16 := ![8,4,3,2,5,6,1]
private def rowCode : Fin 16→ℕ := ![0,1,2,4,8,16,32,21,64,65,66,68,72,80,96,85]
private def invCol : Fin 7→ℕ := ![121,78,42,60,82,102,64]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem eight_rank : eightTable.rank=7 := by
  let L : Matrix (Fin 16) (Fin 7) F₂ := fun i k => ((rowCode i).testBit k).toNat
  let R := eightTable.submatrix basisRow id
  let M := eightTable.submatrix basisRow pivotCol
  let V : Matrix (Fin 7) (Fin 7) F₂ := fun k j => ((invCol j).testBit k).toNat
  have hf : ∀i j,eightTable i j=(L*R) i j := by decide
  have hi : ∀i j,(M*V) i j=(1 : Matrix (Fin 7) (Fin 7) F₂) i j := by decide
  have hF : eightTable=L*R := Matrix.ext hf
  have hI : M*V=1 := Matrix.ext hi
  apply le_antisymm
  · calc
      eightTable.rank=(L*R).rank := congrArg Matrix.rank hF
      _ ≤ L.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 7 := by simpa using Matrix.rank_le_card_width L
  · calc
      7=(1 : Matrix (Fin 7) (Fin 7) F₂).rank := by simp
      _=(M*V).rank := congrArg Matrix.rank hI.symm
      _≤M.rank := Matrix.rank_mul_le_left _ _
      _≤eightTable.rank := Paper7.GraphTensor.rank_restrict _ _ _

theorem strict_one_channel {P : ℕ} (hP : 4≤P) :
    (compress (r:=1) (P:=P) (fun _ => 0) 8).rank=7 ∧
    Nat.card {a : Mask 1 P // admissible (fun _ => 0) 8 a}=8 := by
  classical
  let μ (x : Words 1 P) : Fin 16 := ⟨(x 0).val%16,Nat.mod_lt _ (by decide)⟩
  have hb : 16≤2^P := by exact (Nat.pow_le_pow_right (by decide : 0<2) hP)
  let ι (a : Fin 16) : Words 1 P := fun _ => ⟨a.val,lt_of_lt_of_le a.isLt hb⟩
  let T := rawTable (r:=1) (P:=P) (fun _ => 0) 3
  have he : T=eightTable.submatrix μ μ := by
    ext u v
    change (((∑i : Fin 1,2^(0:ℕ)*(u i).val*(v i).val).testBit 3).toNat : F₂)=_
    simp only [Fin.sum_univ_one,pow_zero,one_mul]
    have hm := congrArg (fun a : ℕ => a.testBit 3) (Nat.mul_mod (u 0).val (v 0).val 16)
    have hbit (t : ℕ) : (t%16).testBit 3=t.testBit 3 := by
      exact Nat.testBit_mod_two_pow t 4 3
    change (((((u 0).val*(v 0).val).testBit 3).toNat):F₂)=
      (((((u 0).val%16*((v 0).val%16)).testBit 3).toNat):F₂)
    rw [show ((u 0).val*(v 0).val).testBit 3=(((u 0).val%16)*((v 0).val%16)).testBit 3 by
      simpa only [hbit] using hm]
  have hl : T.submatrix ι ι=eightTable := by
    rw [he]; ext i j; dsimp [Matrix.submatrix,μ,ι,eightTable]; rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
  have hr : T.rank=eightTable.rank := le_antisymm (he ▸ Paper7.GraphTensor.rank_restrict _ _ _)
    (hl ▸ Paper7.GraphTensor.rank_restrict T ι ι)
  constructor
  · rw [←show 2^(3:ℕ)=8 by decide,←raw_rank]
    exact hr.trans eight_rank
  · rw [unit_mask_card (by omega : 8<2^P)]; decide

#print axioms eight_rank
#print axioms strict_one_channel

end Paper7.MaskRank
