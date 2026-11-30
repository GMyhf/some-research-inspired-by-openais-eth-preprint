import Paper7.MainLayoutBitHeight
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds

/-! A single signed width for the shifted, cleared physical rows. The
coefficient sum bound on the actual rows is preserved with the explicit
Taylor-binomial price, independently of the number of repeated labels. -/

namespace Paper7.PhysicalChart
open Polynomial Finset MainLayout
open scoped Polynomial BigOperators

theorem shifted_bound (Q j:ℕ) (t:ℤ) (p:ℤ[X]) (hp:p.natDegree≤Q) (ht:|t|≤(Q:ℤ)) :
    |(taylor t p).coeff j|≤coeffNorm Q p * 2^((1+Nat.clog 2 (Q+1))*Q) := by
  let b:=Nat.clog 2 (Q+1)
  have qt:(Q:ℤ)≤2^b:=by
    have h:Q≤2^b:=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    exact_mod_cast h
  have val (h:ℕ) (hh:h≤Q) : |((h.choose j:ℕ):ℤ)*p.coeff h*t^(h-j)|≤
      |p.coeff h| *(2:ℤ)^((1+b)*Q) := by
    have comb:(h.choose j:ℤ)≤(2:ℤ)^Q:=by
      exact_mod_cast ((Nat.choose_le_two_pow h j).trans (Nat.pow_le_pow_right (by decide) hh))
    have pwr:|t|^(h-j)≤(2:ℤ)^(b*Q):=by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) (ht.trans qt) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by decide)) (by omega))
    have twop:0≤(2:ℤ)^Q:=by positivity
    have x:=mul_le_mul comb pwr (pow_nonneg (abs_nonneg _) _) twop
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_pow]
    calc
      _ = |p.coeff h| *((h.choose j:ℤ)*|t|^(h-j)):=by ring
      _ ≤ |p.coeff h| *((2:ℤ)^Q*2^(b*Q)):=mul_le_mul_of_nonneg_left x (abs_nonneg _)
      _ = _:=by rw [←pow_add,Nat.add_mul,one_mul]
  have expand:(taylor t p).coeff j=∑h∈range (Q+1),(h.choose j:ℤ)*p.coeff h*t^(h-j):=by
    conv_lhs=>rw [taylor_coeff, p.as_sum_range' (Q+1) (by omega)]
    simp only [map_sum,eval_finset_sum,hasseDeriv_monomial,eval_monomial]
  rw [expand]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [coeffNorm,Finset.sum_mul]
  exact Finset.sum_le_sum (fun h hh=>val h (Nat.le_of_lt_succ (Finset.mem_range.mp hh)))

variable {Q:ℕ} [NeZero Q] {A V I F K:Type} [LinearOrder A] [Fintype A]
variable [Fintype V] [DecidableEq V] {target:I→V} {owner:I→F}
variable (P:Packing (Fin Q) A V I F K target owner)

omit [NeZero Q] [Fintype V] in
theorem degree (lo k:ℕ) (i:I) (v:V) : (intPhysical P lo k i v).natDegree≤k := by
  have inj:Function.Injective (Int.castRingHom ℚ):=Int.cast_injective
  rw [←natDegree_map_eq_of_injective inj,cleared_physical]
  exact (natDegree_C_mul_le ..).trans ((P.physical_degree ..).trans (alternator_degree ..))

def shiftedBits (Q:ℕ):=rowBits Q+(1+Nat.clog 2 (Q+1))*Q

theorem physical_height (t:ℤ) (ht:|t|≤(Q:ℤ)) (lo k:ℕ) (hk:lo+k≤Q) (i:I) (v:V) (j:ℕ) :
    |(taylor t (intPhysical P lo k i v)).coeff j|≤(2:ℤ)^shiftedBits Q := by
  have h:=shifted_bound Q j t (intPhysical P lo k i v) ((degree P ..).trans (by omega)) ht
  have one:coeffNorm Q (intPhysical P lo k i v)≤∑w:V,coeffNorm Q (intPhysical P lo k i w):=
    Finset.single_le_sum (fun w _=>coeffNorm_nonneg Q (intPhysical P lo k i w)) (Finset.mem_univ v)
  rw [shiftedBits,pow_add]
  exact h.trans (mul_le_mul_of_nonneg_right (one.trans (physical_bits P Q lo k hk i)) (by positivity))

#print axioms shifted_bound
#print axioms physical_height

end Paper7.PhysicalChart
