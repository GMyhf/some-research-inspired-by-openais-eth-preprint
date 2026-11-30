import Paper7.AtomicProcessingSampleUnits
import Paper7.FiniteArithmetic
import Paper7.FinitePrecisionIntegerCircuit

/-! The supplied sample gives the arithmetic circuit itself. Each row product
kills every other actual row. Signed separator constants are normalized at the
single chosen width and the whole sum is divided exactly once at the end. -/
namespace Paper7.AtomicProcessing.Sample
open FinitePrecision TreeDescent ProductContraction
open scoped BigOperators
variable {n r : ℕ}

def loss (n B : ℕ) := (n-1)*(B+1)

def factor (raw : Fin n→Fin r→ℤ) (B H : ℕ) (i j : Fin n) : Expr ℤ (Fin r) :=
  if i=j then .atom (.inr 1)
  else match axis raw i j with
    | none => .atom (.inr 0)
    | some k =>
      let rate := unitCoefficient (B+1) H (raw i k-raw j k)
      .binary .mul (.atom (.inr (rate.val:ℤ)))
        (.binary .add (.atom (.inl k)) (.atom (.inr (-raw j k))))

def rowProduct (raw : Fin n→Fin r→ℤ) (B H : ℕ) (i : Fin n) :=
  FiniteArithmetic.prodExpr n (factor raw B H i)

def interpolate (raw : Fin n→Fin r→ℤ) (B p : ℕ) (target : Fin n→Word p) : Expr ℤ (Fin r) :=
  sumExpr n (fun i => .binary .mul (.atom (.inr ((target i).val:ℤ)))
    (rowProduct raw B (loss n B+p) i))

theorem prod_value {I : Type} (n : ℕ) (f : Fin n→Expr ℤ I) (x : I→ℤ) :
    (FiniteArithmetic.prodExpr n f).value x = ∏j,(f j).value x := by
  induction n with
  | zero => simp [FiniteArithmetic.prodExpr,Expr.value,Wire.eval]
  | succ n ih => rw [FiniteArithmetic.prodExpr,Fin.prod_univ_succ,Expr.value,Op.eval,ih]

theorem factor_home (raw : Fin n→Fin r→ℤ) (distinct : Function.Injective raw) (B H : ℕ)
    (size : ∀i k,-((2:ℤ)^B)≤raw i k ∧ raw i k≤2^B) (i j : Fin n) :
    (((factor raw B H i j).value (raw i) : ℤ) : Word H) = if i=j then 1 else 2^(B+1) := by
  by_cases h : i=j
  · simp [factor,h,Expr.value,Wire.eval]
  rw [factor,if_neg h,if_neg h]
  obtain ⟨k,axisOK,apart⟩ := axis_of_distinct raw i j (fun e => h (distinct e))
  rw [axisOK]
  simp only [Expr.value,Wire.eval,Sum.elim_inl,Sum.elim_inr,Op.eval,id_eq,
    Int.cast_mul,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_neg]
  have hi := size i k
  have hj := size j k
  simpa only [Int.cast_sub, sub_eq_add_neg,Int.cast_add,Int.cast_neg] using unit_value (B+1) H (raw i k-raw j k)
    (sub_ne_zero.mpr apart) (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)

theorem factor_away (raw : Fin n→Fin r→ℤ) (B H : ℕ) {i j : Fin n} (ne : i≠j) :
    (factor raw B H i j).value (raw j)=0 := by
  rw [factor,if_neg ne]
  cases axis raw i j <;> simp [Expr.value,Wire.eval,Op.eval]

theorem row_value (raw : Fin n→Fin r→ℤ) (distinct : Function.Injective raw) (B H : ℕ)
    (size : ∀i k,-((2:ℤ)^B)≤raw i k ∧ raw i k≤2^B) (i t : Fin n) :
    (((rowProduct raw B H i).value (raw t) : ℤ) : Word H) = if t=i then 2^(loss n B) else 0 := by
  rw [rowProduct,prod_value,Int.cast_prod]
  by_cases h : t=i
  · subst t; rw [if_pos rfl]; simp_rw [factor_home raw distinct B H size]
    let g := fun j : Fin n => if i=j then (1:Word H) else 2^(B+1)
    have gone : g i=1 := by simp [g]
    change (∏j,g j)=_
    rw [←Finset.prod_erase (Finset.univ : Finset (Fin n)) gone]
    have constant : (∏j∈Finset.univ.erase i,g j)=∏_j∈(Finset.univ : Finset (Fin n)).erase i,(2:Word H)^(B+1) :=
      Finset.prod_congr rfl (fun j mem => if_neg (Ne.symm (Finset.mem_erase.mp mem).1))
    rw [constant,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,←pow_mul,Nat.mul_comm]
    rfl
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [factor_away raw B H (Ne.symm h),Int.cast_zero]

theorem numerator_value (raw : Fin n→Fin r→ℤ) (distinct : Function.Injective raw) (B p : ℕ)
    (size : ∀i k,-((2:ℤ)^B)≤raw i k ∧ raw i k≤2^B) (target : Fin n→Word p) (t : Fin n) :
    ((interpolate raw B p target).compile.run (raw t) () : Word (loss n B+p)) =
      ((2:ℤ)^(loss n B)*((target t).val:ℤ) : ℤ) := by
  rw [Expr.compile_value,interpolate,sumExpr_value,Int.cast_sum]
  simp only [Expr.value,Wire.eval,Op.eval,Sum.elim_inr,id_eq,Int.cast_mul,
    row_value raw distinct B _ size, mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Int.cast_pow,Int.cast_ofNat]
  ring

theorem original (raw : Fin n→Fin r→ℤ) (distinct : Function.Injective raw) (B p : ℕ)
    (size : ∀i k,-((2:ℤ)^B)≤raw i k ∧ raw i k≤2^B) (target : Fin n→Word p) (t : Fin n) :
    let z : Word (loss n B+p) := (interpolate raw B p target).compile.run (raw t) ()
    2^(loss n B) ∣ z.val ∧ publicShift p (loss n B) z=target t := by
  dsimp only
  rw [numerator_value raw distinct B p size]
  have shift (v : ℕ) : 2^(loss n B) ∣ ((((2:ℤ)^(loss n B)*(v:ℤ):ℤ)):Word (loss n B+p)).val ∧
      publicShift p (loss n B) (((2:ℤ)^(loss n B)*(v:ℤ):ℤ):Word (loss n B+p))=(v:Word p) := by
    simpa [normalizeWord,narrow] using normalize_multiple (loss n B) (loss n B) p le_rfl (v:ℤ)
  simpa only [ZMod.natCast_zmod_val] using shift (target t).val

theorem arithmetic_cost (raw : Fin n→Fin r→ℤ) (B p : ℕ) (target : Fin n→Word p) :
    (interpolate raw B p target).compile.gates≤n*(3*n+2) := by
  have hfactor (i j : Fin n) : (factor raw B (loss n B+p) i j).ops≤2 := by
    unfold factor; split
    · exact Nat.zero_le _
    · cases axis raw i j <;> simp [Expr.ops]
  have hrow (i : Fin n) : (rowProduct raw B (loss n B+p) i).ops≤3*n := by
    rw [rowProduct,FiniteArithmetic.prodExpr_ops]
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hfactor i j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at bound
    omega
  rw [Expr.compile_ops,interpolate,sumExpr_ops]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (show (Expr.binary .mul (.atom (.inr ((target i).val:ℤ))) (rowProduct raw B (loss n B+p) i)).ops≤3*n+1 by
      simp only [Expr.ops,Nat.zero_add]; exact Nat.add_le_add_right (hrow i) 1))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at bound
  nlinarith

end Paper7.AtomicProcessing.Sample
