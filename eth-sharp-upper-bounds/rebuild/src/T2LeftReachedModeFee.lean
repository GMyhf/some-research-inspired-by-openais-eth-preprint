import NativeModeRetainedActualCallback
import T2RightModeFeeEventual
import T2ModeMachineGroupingRate
import T2LeftNeutralPadRate

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open Paper7 Filter
open SharpETH.Compact
open SharpETH.Compact.ModeTraversal
open SharpETH.Compact.T2ModeMachine (groups groups_eq_manuscript group_square)
open SharpETH.Compact.NeutralPadding
open SharpETH.ModeBudget (quarterGroups quarterGroups_eq_ceil_root)
open NativeBucket.Width.NativeModeMetadata
open NativeBucket.Width.Menu (sAt)
open scoped BigOperators

private theorem reached_residual_rows (x : BareParityInput) (h : x.scoped.high → Bool) :
    (x.scoped.launch.modeQuery h).rows.length ≤ x.q.rows.length := by
  change ((x.scoped.q.rows.map (x.scoped.launch.row h)).filter
    (fun r => !r.isEmpty)).length ≤ x.q.rows.length
  exact (List.length_filter_le ..).trans (by simp [BareParityInput.scoped,normalizedQuery])

private theorem nat_le_binary_power (b : Nat) : b ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    have pos : 0 < 2^b := by positivity
    omega

/-- The fee of the actual retained padded graph of every legally
reached high-residual mode, uniformly at one eventual threshold. -/
theorem eventually_reached_padded_mode_fee (k B c : Nat) :
    ∀ᶠ n : Nat in atTop,
      ∀ (x : BareParityInput) (h : x.scoped.high → Bool)
        (u : DenotedMode) (ok : legal u.incidences u.buffer.val.K u.deg)
        (pos : 0<n) (L : Nat),
      x.q.n=n → u.q=x.scoped.launch.modeQuery h →
      u.buffer.val.J=groups n → u.buffer.val.K=k*(u.q.rows.length+2*n) →
      x.q.rows.length≤6*n → QuerySyntax x.q k L → L≤B*(Nat.clog 2 n)^c →
      let a := u.padInput ok n pos
      CircuitBlocks.fee a.run.padded.graph.E
        (NativeDfsActive.History.maximum a.run.padded.graph) ≤
        (2*((4+(8*k)*(c+B+3)+2:Nat):ℝ)*Real.sqrt 10)*SharpETH.generalScale n := by
  filter_upwards [eventually_actual_group_degree_cap k B c,eventually_ge_atTop (20:Nat)] with n degree hn
  intro x h u ok pos L xn oq j K rows syn Lcap
  let a := u.padInput ok n pos
  change CircuitBlocks.fee (precisionPad a.a).graph.E
    (NativeDfsActive.History.maximum (precisionPad a.a).graph) ≤ _
  have same : a.a.m.a.q=x.scoped.launch.modeQuery h := oq
  have gj : a.a.m.a.J=groups n := j
  have hj : a.a.m.a.J*a.a.m.a.J≤4*n := by
    rw [gj]
    have hreal : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have root_le : Real.sqrt (n:ℝ)≤n := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg n)).mp
      rw [Real.sq_sqrt (Nat.cast_nonneg n),pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg n)
    have sq := (group_square n (by omega)).trans
      (mul_le_mul_of_nonneg_left (root_le) (by norm_num : (0:ℝ)≤4))
    exact_mod_cast sq
  have rr : u.q.rows.length≤6*n := by
    rw [oq]
    exact (reached_residual_rows x h).trans rows
  have hk : u.buffer.val.K≤(8*k)*n := by
    rw [K]
    calc
      _ ≤ k*(8*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have mode : (∑ q, a.a.m.d q)≤u.buffer.val.K := ok.2
  let t := Nat.clog 2 n
  have t2 : 2≤t := by
    by_contra! lt
    have hh := Nat.le_pow_clog (by decide : 1<2) n
    have hh' : 2^t≤2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    change n≤2^t at hh
    omega
  have Bpow : B≤t^B :=
    (nat_le_binary_power B).trans (Nat.pow_le_pow_left t2 _)
  have Lpow : L≤t^(c+B) := by
    rw [pow_add]
    calc
      L ≤ B*t^c := Lcap
      _ ≤ t^B*t^c := Nat.mul_le_mul_right _ Bpow
      _ = _ := Nat.mul_comm ..
  have syntaxBound := actual_residual_sourceSyntax x h a.a k L same syn
  have capacity := actual_total_slot_capacity_by_syntax a.a k L syntaxBound
  have inc : (∑ q, (sAt a.a.m.a a.a.m.d q).b.Ngh)≤u.buffer.val.K*t^(c+B) := by
    apply capacity.trans
    change u.q.rows.length*(L*k)≤u.buffer.val.K*t^(c+B)
    have m : u.q.rows.length*k≤u.buffer.val.K := by
      rw [K,Nat.mul_comm u.q.rows.length k]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    calc
      _ = (u.q.rows.length*k)*L := by ring
      _ ≤ _ := Nat.mul_le_mul m Lpow
  apply actual_padded_mode_fee_at_density (precisionPad a.a) (A:=4)
    (C:=8*k) (c:=c+B) hn pos (Nat.le_refl n) hj hk mode inc
  have grou : a.a.m.a.J=quarterGroups n := by rw [gj,groups_eq_manuscript,quarterGroups_eq_ceil_root]
  exact degree x h a.a L xn same grou rows syn Lcap

#print axioms eventually_reached_padded_mode_fee
end SharpETH.HighLaunch