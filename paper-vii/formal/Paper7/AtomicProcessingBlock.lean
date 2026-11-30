import Paper7.FinitePrecisionParityCircuit
import Paper7.AlgebraPermissionAtomicBits

/-! One branchless block decoder. The only quotients have publicly known exponents.
The first layer works on the same incoming word for every digit. The second layer
subtracts the digit bank's weighted sum from that word before shifting the tail. -/
namespace Paper7.AtomicProcessing
open FinitePrecision TreeDescent HomogeneousCompilation ProductContraction
open scoped BigOperators

def numerator (j : ℕ) : Circuit ℤ Unit Unit := (fallExpr (2^j)).compile

theorem numerator_cost (j : ℕ) : (numerator j).gates = 2*2^j := by
  simp [numerator, Expr.compile_ops, fallExpr_cost]

noncomputable def productWord (j b h : ℕ) (x : Word (b+h)) : Word (b+h) :=
  (numerator j).evalMap (Int.castRingHom _) (fun _ => x) ()

theorem product_value (j b h n : ℕ) : productWord j b h (n : Word (b+h)) =
    ((2^(binLoss j)*(oddFactor j*n.choose (2^j)) : ℕ) : Word (b+h)) := by
  rw [productWord, numerator, expr_compile,
    fallExpr_values, Nat.descFactorial_eq_factorial_mul_choose, (oddFactor_spec j).2]
  simp [mul_assoc]

theorem loss_mono {j s : ℕ} (hj : j≤s) : binLoss j≤binLoss s :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hj) 1

def legalInput (j s h : ℕ) (hj : j≤s) (z : Word (binLoss s+h)) :=
  narrow (Nat.add_le_add_right (loss_mono hj) h) z

noncomputable def literal (s h : ℕ) (x : Word (binLoss s+h)) (j : Fin s) : Word h :=
  ParityCircuit.parity h
    (normalizeWord (binLoss j) (binLoss s) h (loss_mono j.isLt.le) (productWord j _ h x))

theorem legal_literal (s h n : ℕ) (j : Fin s) :
    2^(binLoss j) ∣ (legalInput j s h j.isLt.le (productWord j _ h n)).val ∧
    literal s h n j = ((n.testBit j).toNat : Word h) := by
  let v := oddFactor j * n.choose (2^(j:ℕ))
  have hx := normalize_multiple (binLoss j) (binLoss s) h (loss_mono j.isLt.le) (v : ℤ)
  have hz : 2^(binLoss j) ∣ (legalInput j s h j.isLt.le (productWord j _ h n)).val ∧
      normalizeWord (binLoss j) (binLoss s) h (loss_mono j.isLt.le)
        (productWord j _ h (n : Word (binLoss s+h))) = (v : Word h) := by
    simpa only [product_value, legalInput, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using hx
  refine ⟨hz.1, ?_⟩
  rw [literal, hz.2, ParityCircuit.parity_nat]
  have hodd : oddFactor j % 2 = 1 := Nat.odd_iff.mp (oddFactor_spec j).1
  have hc := choose_power_two_digit n j
  change n.choose (2^(j:ℕ)) % 2 = (n.testBit j).toNat % 2 at hc
  have hv : v%2 = (n.testBit j).toNat := by
    dsimp only [v]
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod, hc]
    cases n.testBit j <;> decide
  rw [hv]

def assemble {R : Type} [Semiring R] {s : ℕ} (digits : Fin s → R) : R :=
  ∑ j : Fin s, 2^(j:ℕ)*digits j

theorem assemble_bits {R : Type} [Semiring R] (s n : ℕ) :
    assemble (R := R) (s := s) (fun j => ((n.testBit j).toNat : R)) =
      ((n % 2^s : ℕ) : R) := by
  have ht := congrArg (fun v : ℕ => (v : R)) (AtomicBits.window n s)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ←Fin.sum_univ_eq_sum_range, assemble] using ht

noncomputable def residual (s k : ℕ) (x : Word (binLoss s+(s+k)))
    (digits : Fin s → Word (s+k)) : Word (s+k) :=
  narrow (Nat.le_add_left _ _) x - assemble digits

noncomputable def tail (s k : ℕ) (x : Word (binLoss s+(s+k)))
    (digits : Fin s → Word (s+k)) : Word k :=
  publicShift k s (residual s k x digits)

theorem legal_tail (s k n : ℕ) (digits : Fin s → Word (s+k))
    (hd : ∀ j, digits j = ((n.testBit j).toNat : Word (s+k))) :
    2^s ∣ (residual s k n digits).val ∧ tail s k n digits = ((n / 2^s : ℕ) : Word k) := by
  have hres : residual s k n digits = ((2^s*(n/2^s):ℕ) : Word (s+k)) := by
    rw [residual, funext hd, assemble_bits, map_natCast]
    have h := congrArg (fun q : ℕ => (q : Word (s+k))) (Nat.mod_add_div n (2^s))
    push_cast at h ⊢
    linear_combination -h
  rw [tail, hres]
  have step (v : ℕ) : 2^s ∣ ((2^s*v : ℕ) : Word (s+k)).val ∧
      publicShift k s ((2^s*v : ℕ) : Word (s+k)) = (v : Word k) := by
    simpa [normalizeWord, narrow] using normalize_multiple s s k le_rfl (v : ℤ)
  exact step _

structure Block (s k : ℕ) where
  digits : Fin s → Word (s+k)
  remaining : Word k

noncomputable def block (s k : ℕ) (x : Word (binLoss s+(s+k))) : Block s k :=
  let digits := literal s (s+k) x
  ⟨digits, tail s k x digits⟩

theorem block_values (s k n : ℕ) :
    (∀ j, (block s k n).digits j = ((n.testBit j).toNat : Word (s+k))) ∧
    (block s k n).remaining = ((n/2^s : ℕ) : Word k) := by
  have hd := fun j => (legal_literal s (s+k) n j).2
  exact ⟨hd, (legal_tail s k n _ hd).2⟩

end Paper7.AtomicProcessing
