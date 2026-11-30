import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact quantifiers for a fixed exponent bound under every fixed
polynomial input expansion. Natural input lengths and real arguments
are distinguished in the statement. -/

namespace Paper7.ReductionScale
open Filter Asymptotics

def Stable (f : ℝ→ℝ) : Prop :=
  ∀k : ℕ,0<k→∀ε : ℝ,0<ε→∃N₀ : ℕ,∀N : ℕ,N₀≤N→f ((N:ℝ)^k)≤ε*N

def Subpower (f : ℝ→ℝ) : Prop :=
  ∀η : ℝ,0<η→∃T : ℝ,∀t : ℝ,T≤t→f t≤t^η

theorem subpower_stable {f : ℝ→ℝ} (h : Subpower f) : Stable f := by
  intro k hk ε he
  have kr:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨T,hT⟩:=h (1/(2*k)) (by positivity)
  let C:=max 1 (max T (1/ε^2))
  refine ⟨⌈C⌉₊,fun N hN=>?_⟩
  have large:C≤(N:ℝ):=(Nat.le_ceil C).trans (by exact_mod_cast hN)
  have one:1≤(N:ℝ):=(le_max_left ..).trans large
  have value:T≤(N:ℝ):=(le_max_left T (1/ε^2)).trans ((le_max_right ..).trans large)
  have ratio:1/ε^2≤(N:ℝ):=(le_max_right T (1/ε^2)).trans ((le_max_right ..).trans large)
  have bound:=hT ((N:ℝ)^k) (value.trans (le_self_pow₀ one (Nat.ne_of_gt hk)))
  have power:((N:ℝ)^k)^(1/(2*(k:ℝ)))=Real.sqrt (N:ℝ):=by
    rw [←Real.rpow_natCast_mul (by positivity)]
    have exponent:(k:ℝ)*(1/(2*(k:ℝ)))=1/2:=by field_simp
    rw [exponent,Real.sqrt_eq_rpow]
  rw [power] at bound
  refine bound.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have enough:1≤(N:ℝ)*ε^2:=(div_le_iff₀ (sq_pos_of_pos he)).mp ratio
  have scaled:=mul_le_mul_of_nonneg_left enough (by positivity : 0≤(N:ℝ))
  nlinarith

theorem stable_subpower {f : ℝ→ℝ} (mono : MonotoneOn f (Set.Ici 1))
    (h : Stable f) : Subpower f := by
  intro η hη
  obtain ⟨k,hk⟩:=exists_nat_gt (max 1 η⁻¹)
  have oneK:1<(k:ℝ):=(le_max_left ..).trans_lt hk
  have kr:0<(k:ℝ):=by linarith
  have kn:0<k:=by exact_mod_cast kr
  have inverse:(k:ℝ)⁻¹≤η:=by
    have e:η⁻¹<(k:ℝ):=(le_max_right ..).trans_lt hk
    exact (inv_le_comm₀ kr hη).mpr e.le
  obtain ⟨N₀,hN⟩:=h k kn (1/2) (by norm_num)
  refine ⟨((N₀:ℝ)+1)^k,fun t ht=>?_⟩
  have one:1≤t:=(one_le_pow₀ (by have q:0≤(N₀:ℝ):=Nat.cast_nonneg N₀;linarith : 1≤(N₀:ℝ)+1)).trans ht
  have nonneg:0≤t:=by linarith
  let u:=t^((k:ℝ)⁻¹)
  let N:=⌈u⌉₊
  have upos:0≤u:=Real.rpow_nonneg nonneg _
  have ulower:(N₀:ℝ)+1≤u:=by
    have b:=Real.rpow_le_rpow (by positivity : 0≤((N₀:ℝ)+1)^k) ht (inv_nonneg.mpr kr.le)
    simpa only [Real.pow_rpow_inv_natCast (by positivity : 0≤(N₀:ℝ)+1) (Nat.ne_of_gt kn)] using b
  have input:N₀≤N:=by
    have b:=ulower.trans (Nat.le_ceil u)
    exact_mod_cast (show (N₀:ℝ)≤(N:ℝ) by dsimp [N];linarith)
  have un:1≤u:=by linarith
  have reach:t≤(N:ℝ)^k:=by
    rw [←Real.rpow_inv_natCast_pow nonneg (Nat.ne_of_gt kn)]
    exact pow_le_pow_left₀ upos (Nat.le_ceil u) _
  have rounded:(N:ℝ)≤2*u:=by
    have b:=Nat.ceil_lt_add_one upos
    dsimp [N];linarith
  have compare:=mono one ((one_le_pow₀ ((Nat.le_ceil u).trans' un))) reach
  exact compare.trans ((hN N input).trans ((show (1/2:ℝ)*N≤u by linarith).trans
    (Real.rpow_le_rpow_of_exponent_le one inverse)))

theorem polynomial_stability {f : ℝ→ℝ} (mono : MonotoneOn f (Set.Ici 1)) :
    Stable f↔Subpower f := ⟨stable_subpower mono,subpower_stable⟩

theorem stable_littleO {f : ℝ→ℝ} (nonneg : ∀t : ℝ,1≤t→0≤f t) :
    Stable f↔∀k : ℕ,0<k→(fun N : ℕ=>f ((N:ℝ)^k)) =o[atTop] (fun N : ℕ=>(N:ℝ)) := by
  constructor
  · intro h k hk
    apply IsLittleO.of_bound
    intro c hc
    obtain ⟨N₀,hN⟩:=h k hk c hc
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hlarge
    have one:1≤(N:ℝ):=by exact_mod_cast (le_max_right N₀ 1).trans hlarge
    have natNonneg:0≤(N:ℝ):=Nat.cast_nonneg N
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg _ (one_le_pow₀ one)),
      abs_of_nonneg natNonneg] using hN N ((le_max_left ..).trans hlarge)
  · intro h k hk c hc
    obtain ⟨N₀,hN⟩:=eventually_atTop.mp ((h k hk).bound hc)
    refine ⟨N₀,fun N hlarge=>?_⟩
    have b:=hN N hlarge
    have natNonneg:0≤(N:ℝ):=Nat.cast_nonneg N
    simp only [Real.norm_eq_abs,abs_of_nonneg natNonneg] at b
    exact (le_abs_self _).trans b

theorem polynomial_argument {f : ℝ→ℝ} (mono : MonotoneOn f (Set.Ici 1))
    (h : Stable f) (C : ℝ) (k : ℕ) (m : ℕ→ℝ)
    (positive : ∀N : ℕ,1≤N→1≤m N)
    (size : ∀N : ℕ,1≤N→m N≤C*(N:ℝ)^k) :
    ∀ε : ℝ,0<ε→∃N₀ : ℕ,∀N : ℕ,N₀≤N→f (m N)≤ε*N := by
  intro ε he
  obtain ⟨N₀,hN⟩:=h (k+1) (by omega) ε he
  refine ⟨max N₀ ⌈max 1 C⌉₊,fun N hlarge=>?_⟩
  have bound:max 1 C≤(N:ℝ):=(Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right N₀ ⌈max 1 C⌉₊).trans hlarge)
  have one:1≤(N:ℝ):=(le_max_left ..).trans bound
  have oneN:1≤N:=by exact_mod_cast one
  have expanded:m N≤(N:ℝ)^(k+1):=by
    calc
      m N≤C*(N:ℝ)^k:=size N oneN
      _≤(N:ℝ)*(N:ℝ)^k:=mul_le_mul_of_nonneg_right ((le_max_right ..).trans bound) (by positivity)
      _=(N:ℝ)^(k+1):=by rw [pow_succ];ring
  exact (mono (positive N oneN) (one_le_pow₀ one) expanded).trans
    (hN N ((le_max_left ..).trans hlarge))

#print axioms polynomial_stability
#print axioms stable_littleO
#print axioms polynomial_argument
end Paper7.ReductionScale
