import Paper7.FinitePrecisionDigitTrace
import Paper7.ArithmeticCompilation
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Algebra.Ring.GeomSum

/-! Replace each partial halving by the single total Newton gate choose(x,2).
The remaining reciprocal is a compiled binary geometric sum, with no unit
gate or value-dependent control. -/

namespace Paper7.FinitePrecision.ParityCircuit

open Paper7.ProductContraction Paper7.SharedCircuit Paper7.ArithmeticCompilation
open scoped BigOperators

def quadratic (w:ℕ) (x:Word (1+w)) : Word w := publicShift w 1 (x*(x-1))

private theorem double_shift (w:ℕ) (z:ℤ) :
    2∣(((2*z:ℤ):Word (1+w))).val ∧ publicShift w 1 ((2*z:ℤ):Word (1+w))=(z:Word w) := by
  simpa [normalizeWord,narrow] using normalize_multiple 1 1 w le_rfl z

theorem quadratic_nat (w n:ℕ) :
    2∣((n:Word (1+w))*((n:Word (1+w))-1)).val ∧
      quadratic w (n:Word (1+w))=(n.choose 2:Word w) := by
  have he : (n:Word (1+w))*((n:Word (1+w))-1)=((2*(n.choose 2:ℤ):ℤ):Word (1+w)) := by
    rw [←Nat.cast_descFactorial_two,Nat.descFactorial_eq_factorial_mul_choose]
    norm_num
  rw [quadratic,he]
  simpa only [Int.cast_natCast] using double_shift w (n.choose 2)

theorem quadratic_even (w:ℕ) (q:ℤ) :
    quadratic w ((2*q:ℤ):Word (1+w))=(q*(2*q-1):ℤ) := by
  have he : ((2*q:ℤ):Word (1+w))*(((2*q:ℤ):Word (1+w))-1)=
      ((2*(q*(2*q-1)):ℤ):Word (1+w)) := by push_cast;ring
  rw [quadratic,he,(double_shift w _).2]

def source : Program (ArithGate Unit ℤ) 1 := .push .empty (.input ())

def geo (w:ℕ) := ArithmeticCompilation.geometric source 0 w

theorem geo_cost (w:ℕ) : (geo w).length≤3+5*w.size :=
  ArithmeticCompilation.geometric_cost source 0 w

noncomputable def geom (w:ℕ) (x:Word w) : Word w :=
  ((geo w).body.mapConstants (Int.castRingHom (Word w))).values (fun _=>x) (geo w).sum

theorem geom_eval (w:ℕ) (x:Word w) : geom w x=∑j∈Finset.range w,x^j :=
  (ArithmeticCompilation.geometric_correct (Int.castRingHom (Word w)) source 0 w (fun _=>x)).2.2.2.2

theorem even_inverse (w:ℕ) (q:ℤ) :
    let z:=((2*q:ℤ):Word w)
    (z-1)*(-geom w z)=1 := by
  dsimp only
  rw [geom_eval,mul_neg,mul_geom_sum]
  have hz : (2:Word w)^w=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  simp only [Int.cast_mul,Int.cast_ofNat,mul_pow,hz,zero_mul,zero_sub,neg_neg]

noncomputable def quadraticHalf (w:ℕ) (z:Word (1+w)) : Word w :=
  quadratic w z * (-geom w (narrow (Nat.le_add_left w 1) z))

theorem quadraticHalf_even (w:ℕ) (q:ℤ) :
    quadraticHalf w ((2*q:ℤ):Word (1+w))=(q:Word w) := by
  rw [quadraticHalf,quadratic_even,map_intCast,Int.cast_mul,Int.cast_sub,Int.cast_one,
    mul_assoc,even_inverse,mul_one]

noncomputable def quadraticNext (w:ℕ) (x:Word (1+w)) :=
  quadraticHalf w (remainder (1+w) x)

theorem quadraticNext_eq (w:ℕ) (x:Word (1+w)) : quadraticNext w x=next w x := by
  rw [←ZMod.natCast_zmod_val x]
  generalize x.val=n
  rw [quadraticNext,remainder_nat,(next_correct w n).2]
  have h (q:ℕ) : quadraticHalf w ((2*q:ℕ):Word (1+w))=(q:Word w) := by
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] using
      quadraticHalf_even w (q:ℤ)
  exact h (n/2)

noncomputable def quadraticDigit (w:ℕ) : (j:ℕ)→Word (width w j)→Word w
  | 0,x => parity w x
  | j+1,x => quadraticDigit w j (quadraticNext (width w j) x)

theorem quadraticDigit_eq (w j:ℕ) (x:Word (width w j)) :
    quadraticDigit w j x=digit w j x := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [digit,quadraticDigit,quadraticNext_eq,ih]

#print axioms quadratic_nat
#print axioms geo_cost
#print axioms even_inverse
#print axioms quadraticDigit_eq

end Paper7.FinitePrecision.ParityCircuit
