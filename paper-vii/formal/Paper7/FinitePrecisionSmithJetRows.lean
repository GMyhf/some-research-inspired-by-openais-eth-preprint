import Paper7.AlgebraPermissionJetProductOriginal
import Paper7.NativeBinaryMultiplyPrice

/-! Count the emitted, single-bit operations of the original jet multiplier,
including the construction of its power-basis table from the monic coefficients. -/
namespace Paper7.FinitePrecision.SmithDigits.JetCosts

open NativeBinary WordSimulation.MultiTape Interpreter Flat
open PermissionCompanionCell PermissionCompanionLayout PermissionCoordinateBlocks PermissionCoordinateGrid
open PermissionCoordinateSweep PermissionJetProductCell

private theorem bounded_rows {A : Type} (f : ℕ → List A) (n h : ℕ)
    (bound : ∀ i, i<n → (f i).length≤h) : ((List.range n).flatMap f).length≤n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => bound i (by omega))) (bound n (by omega))

theorem stage_bits (w n u z r k : ℕ) : (stage w n u z r k).length≤20*(w+1)^2 := by
  unfold stage
  split
  · simp only [seedRows,add_length]
    nlinarith
  · simp only [runCell,List.length_append,mul_length,sub_length]
    nlinarith

theorem table_bits (w n u z : ℕ) : (PermissionCompanionTable.tableRows w n u z).length ≤
    (1+40*(n+1)^2+(n+1)^3)*(w+1)^2 := by
  let e := n+1
  have stages := bounded_rows (indexed w n u z) (2*e*e) (20*(w+1)^2)
    (fun i _ => stage_bits w n u z (i/e) (i%e))
  have scatter := bounded_rows (fun i => copyRows w (PermissionCompanionTable.pick w n z i) (u+w*i)) (e*e*e) w
    (fun i _ => (by simp [copyRows,map_length]))
  simp only [PermissionCompanionTable.tableRows,states,List.length_append,zeroRows,map_length,PermissionCompanionScatter.copy]
  change w+_+_ ≤ (1+40*e^2+e^3)*(w+1)^2
  have ew : e*e*e*w ≤ e^3*(w+1)^2 := by
    rw [show e^3=e*e*e by ring]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith only [stages,scatter,ew,Nat.zero_le (w*w),Nat.zero_le w]

theorem accumulation_bits {I : Type} (w : ℕ) (addr : I → Three ℕ) (d : ℕ) (l : List I) :
    (sweep w addr d l).length ≤ l.length*(30*(w+1)^2) := by
  induction l generalizing d with
  | nil => simp [sweep]
  | cons i is ih =>
    simp only [sweep,List.length_append,List.length_cons,block,PermissionCoordinateAccumulate.step,
      mul_length,add_length]
    have ht := ih (PermissionCoordinateAccumulate.destination w d)
    nlinarith

theorem cell_bits (w ell e a b t d q k : ℕ) :
    (cellCode w ell e a b t d q k).length ≤ (2+30*(q+1)*e^2)*(w+1)^2 := by
  have h := accumulation_bits w (sources w e a b t q k) (scratch w d ell e) (grid e q)
  rw [grid_len] at h
  simp only [cellCode,program,List.length_append,zeroRows,copyRows,map_length]
  nlinarith only [h,Nat.zero_le (w*w),Nat.zero_le w]

theorem product_bits (w ell e a b t d : ℕ) (he : 0<e) (hl : 0<ell) :
    (PermissionJetProductFile.full w ell e a b t d).length ≤
      (2*(ell*e)+30*(ell*e)^3)*(w+1)^2 := by
  let B := (2+30*ell*e^2)*(w+1)^2
  have sweep_ := bounded_rows (PermissionJetProductFile.piece w ell e a b t d) (ell*e) B (by
    intro i hi
    have hq : i/e+1≤ell := (Nat.div_lt_iff_lt_mul he).mpr hi
    apply (cell_bits w ell e a b t d (i/e) (i%e)).trans
    dsimp only [B]
    gcongr)
  have plus : (ell*e)*(ell*e^2) ≤ (ell*e)^3 := by
    calc
      _ = ell^2*e^3 := by ring
      _ ≤ ell^3*e^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by decide))
      _ = _ := by ring
  change (List.flatMap _ _).length ≤ _
  apply sweep_.trans
  calc
    ell*e*B = (2*(ell*e)+30*((ell*e)*(ell*e^2)))*(w+1)^2 := by dsimp only [B];ring
    _ ≤ _ := by gcongr

/-- e=n+1 is the degree of the supplied monic defining polynomial. -/
theorem cubic_bits (w ell n : ℕ) (hl : 0<ell) :
    (PermissionJetProductOriginal.code_ w ell n).length ≤ 80*(ell*(n+1)+1)^3*(w+1)^2 := by
  let e := n+1
  let d := ell*e
  have he : 0<e := Nat.zero_lt_succ n
  have ed : e≤d := Nat.le_mul_of_pos_left e hl
  unfold PermissionJetProductOriginal.code_
  rw [List.length_append]
  apply (Nat.add_le_add (table_bits ..) (product_bits _ _ _ _ _ _ _ he hl)).trans
  change (1+40*e^2+e^3)*(w+1)^2 + (2*d+30*d^3)*(w+1)^2 ≤ 80*(d+1)^3*(w+1)^2
  rw [←Nat.add_mul]
  apply Nat.mul_le_mul_right
  have e2 := Nat.pow_le_pow_left ed 2
  have e3 := Nat.pow_le_pow_left ed 3
  nlinarith only [e2,e3,Nat.zero_le (d*d),Nat.zero_le d,Nat.zero_le (d^3)]

end Paper7.FinitePrecision.SmithDigits.JetCosts

#print axioms Paper7.FinitePrecision.SmithDigits.JetCosts.cubic_bits
