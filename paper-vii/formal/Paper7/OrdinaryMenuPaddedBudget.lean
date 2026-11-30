import Paper7.OrdinaryMenuPaddedOriginal
import Paper7.OrdinaryMenuPaddedPhysicalSchedule

/-! Uniform total rank costs from the very same route-dependent margins.
The integer floor in the exponential lower bound is kept explicitly. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open Finset RouteBias Filter
open scoped Classical BigOperators Topology

theorem coordinate_width_le {u v:ℕ} (q:Coordinates u v):
    RouteBias.width q≤Fintype.card (Coordinates u v):=by
  simp only [Coordinates,Fintype.card_sum,Fintype.card_fin]
  cases q <;> simp only [RouteBias.width,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem weighted_total {J:Type} [Fintype J] (c:J→ℕ) (m:J→ℕ) (d:ℕ)
    (lower:∀j,d≤m j) (price:1≤∑j,(c j:ℚ)/(2:ℚ)^m j):
    (2:ℚ)^d≤∑j,(c j:ℚ):=by
  have terms:∀j,(c j:ℚ)/(2:ℚ)^m j≤(c j:ℚ)/(2:ℚ)^d:=by
    intro j
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ (by norm_num:1≤(2:ℚ)) (lower j)
  have bound:1≤(∑j,(c j:ℚ))/(2:ℚ)^d:=by
    rw [sum_div]
    exact price.trans (sum_le_sum (fun j _=>terms j))
  simpa only [one_mul] using (le_div_iff₀ (by positivity:(0:ℚ)<2^d)).mp bound

def uniformMargin (N Q:ℕ):=N/(30720000*(3840*Q).sqrt)
def logarithmicMargin (N:ℕ):=uniformMargin N (40*Nat.clog 2 N)

theorem uniform_margin {N Q u v:ℕ} (m:Coordinates u v→ℕ)
    (scale:∀q,N≤30720000*m q*(3840*RouteBias.width q).sqrt)
    (widths:∀q:Coordinates u v,RouteBias.width q≤Q) (q:Coordinates u v):uniformMargin N Q≤m q:=by
  apply Nat.div_le_of_le_mul
  have grow: (3840*RouteBias.width q).sqrt≤(3840*Q).sqrt:=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 3840 (widths q))
  exact (scale q).trans ((Nat.mul_le_mul_left (30720000*m q) grow).trans_eq (by ring))

theorem logarithmic_margin {N u v:ℕ} (m:Coordinates u v→ℕ)
    (scale:∀q,N≤30720000*m q*(3840*RouteBias.width q).sqrt)
    (coordinates:Fintype.card (Coordinates u v)≤40*Nat.clog 2 N)
    (q:Coordinates u v):logarithmicMargin N≤m q:=
  uniform_margin m scale (fun q=>(coordinate_width_le q).trans coordinates) q

theorem logarithmic_total {J:Type} [Fintype J] {N u v:ℕ}
    (m:Coordinates u v→ℕ) (q:J→Coordinates u v) (c:J→ℕ)
    (scale:∀q,N≤30720000*m q*(3840*RouteBias.width q).sqrt)
    (coordinates:Fintype.card (Coordinates u v)≤40*Nat.clog 2 N)
    (price:1≤∑j,(c j:ℚ)/(2:ℚ)^m (q j)):
    2^logarithmicMargin N≤∑j,c j:=by
  exact_mod_cast weighted_total c (m∘q) (logarithmicMargin N)
    (fun j=>logarithmic_margin m scale coordinates (q j)) price

theorem division_scale (N D:ℕ) (positive:0<D) (room:D≤N):
    N≤2*D*(N/D):=by
  have live:1≤N/D:=(Nat.le_div_iff_mul_le positive).mpr (by simpa using room)
  have high:=Nat.lt_mul_div_succ N positive
  calc N≤D*(N/D+1):=high.le
       _≤D*(2*(N/D)):=Nat.mul_le_mul_left _ (by omega)
       _=2*D*(N/D):=by ring

theorem logarithmic_exponent:∀ᶠ N:ℕ in atTop,
    N≤48168960000*logarithmicMargin N*(Nat.clog 2 N).sqrt:=by
  filter_upwards [eventually_ge_atTop (30720000^2*153600),eventually_ge_atTop 2]
    with N enough large
  let L:=Nat.clog 2 N
  let D:=30720000*(153600*L).sqrt
  have lp:0<L:=Nat.clog_pos (by decide:1<2) large
  have ln:L≤N:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_two_pow_self.le)
  have dsq:D^2≤30720000^2*(153600*L):=by
    dsimp [D]
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  have room:D≤N:=by
    have first:30720000^2*(153600*L)≤(30720000^2*153600)*N:=by
      calc _=(30720000^2*153600)*L:=by ring
           _≤(30720000^2*153600)*N:=Nat.mul_le_mul_left _ ln
    have last:(30720000^2*153600)*N≤N*N:=Nat.mul_le_mul_right _ enough
    nlinarith only [dsq,first,last]
  have lroot:0<L.sqrt:=Nat.sqrt_pos.mpr lp
  have high:L<(L.sqrt+1)^2:=by
    simpa only [Nat.succ_eq_add_one,pow_two] using Nat.lt_succ_sqrt L
  have rootSquare:L.sqrt≤L.sqrt^2:=Nat.le_self_pow (by decide) _
  have sqrtBound:(153600*L).sqrt≤784*L.sqrt:=by
    apply Nat.le_of_lt_succ
    apply (Nat.sqrt_lt).mpr
    nlinarith only [high,lroot,rootSquare]
  have positive:0<D:=Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr (Nat.mul_pos (by decide) lp))
  have floorEq:N/D=logarithmicMargin N:=by
    unfold logarithmicMargin uniformMargin
    change N/(30720000*(153600*L).sqrt)=N/(30720000*(3840*(40*L)).sqrt)
    rw [show 3840*(40*L)=153600*L by ring]
  have scaled:=division_scale N D positive room
  rw [floorEq] at scaled
  have cap:D≤24084480000*L.sqrt:=by
    exact (Nat.mul_le_mul_left 30720000 sqrtBound).trans_eq (by ring)
  exact scaled.trans ((Nat.mul_le_mul_right (logarithmicMargin N)
    (Nat.mul_le_mul_left 2 cap)).trans_eq (by ring))

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.weighted_total
#print axioms Paper7.OrdinaryMenuCore.Padded.logarithmic_total
#print axioms Paper7.OrdinaryMenuCore.Padded.logarithmic_exponent
