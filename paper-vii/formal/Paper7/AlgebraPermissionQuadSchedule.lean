import Paper7.AlgebraPermissionRetainedQuads
import Paper7.AlgebraTwoPrinted

/-! The printed temporal budget, with a common parameter for survivor count,
gives a linear number of retained quadruples and the square-root margins at
both physical layouts. -/

namespace Paper7.PermissionQuadSchedule

open Finset Filter TwoPrinted TwoSchedule RouteBias HeavyWords SourceUnions OrdinaryPermissions
  PermissionRetainedQuads PermissionRejectedPairs PairBias MainAverage
open scoped Classical BigOperators Topology

theorem eventually_room : ∀ᶠ N : ℕ in atTop, 500000≤Nat.clog 2 N ∧ 40≤N ∧
    ∀ q, q≤17+8*Nat.clog 2 N → TwoSchedule.threshold q ≤ N/20 := by
  filter_upwards [MainSparse.clog_atTop.eventually (eventually_ge_atTop 500000),
    eventually_ge_atTop 40,MainSparse.clog_power_eventually (20*(528*640000^2)*25^2) 2] with N lg large grow
  refine ⟨lg,large,fun q hq=>(Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
  have bound : q≤25*Nat.clog 2 N := by omega
  calc
    _ = (20*(528*640000^2))*q^2 := by unfold TwoSchedule.threshold;ring
    _ ≤ (20*(528*640000^2))*(25*Nat.clog 2 N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = (20*(528*640000^2)*25^2)*(Nat.clog 2 N)^2 := by ring
    _ ≤ N := grow

theorem tightened (k w : ℕ) :
    4*(margin k w:ℚ) ≤ (2/3:ℚ)*k*(3*CommonBias.scale w/1600) := by
  let h : ℚ := (w.sqrt+1:ℕ)
  have hp : 0<h := by dsimp [h];positivity
  have bound : (margin k w:ℚ)*(640000*h) ≤ k := by
    dsimp only [h]
    exact_mod_cast Nat.div_mul_le_self k (denominator w)
  change 4*(margin k w:ℚ) ≤ 2/3 * k * (3*(1/(200*h))/1600)
  field_simp
  linarith only [bound]

theorem floor_margin {N w q : ℕ} (large : 40≤N) (wp : 0<w) (wq : w≤q) (room : threshold q≤N/20) :
    N ≤ 102400000*margin (N/20) w*w.sqrt := by
  have lim := (ready wp wq room).2.2.2
  have orig : N≤40*(N/20) := by omega
  have t : w.sqrt+1≤2*w.sqrt := by have := Nat.sqrt_pos.mpr wp;omega
  calc
    _ ≤ 40*(N/20) := orig
    _ ≤ 40*(2*denominator w*margin (N/20) w) := Nat.mul_le_mul_left _ lim
    _ ≤ 40*(2*(640000*(2*w.sqrt))*margin (N/20) w) := by unfold denominator; gcongr
    _ = _ := by ring

variable {E Q J : Type} [Fintype E] [Fintype Q] [Fintype J] [Nonempty J] {N : ℕ}
  (e : Live N J ≃ E) (S : Finset E) [Nonempty S] (b : S→ℚ) (c : Q→E→Bool) (widths : Q→ℕ)

theorem attain (large : 40≤N) (room : threshold (Fintype.card (Option Q))≤N/20)
    (wp : ∀ q, 0<widths q ∧ widths q≤Fintype.card (Option Q))
    (mass : 99*Fintype.card E≤100*S.card)
    (bb : ∀ x, |b x|≤1)
    (common : ∀ q, 3*CommonBias.scale (widths q)/1600 ≤
      |mean (fun x:S=>b x*PairBias.centered (fun y:S=>c q y.val) x)|) :
    let fit : 6*(N/20)≤N := by omega
    ∃ σ : Equiv.Perm (Fin N), ∃ marks : Fin (N/20) → PairRounding.Option J,
      N/20 ≤ 2*(retained e S fit σ marks).card ∧ ∀ q,
      (margin (N/20) (widths q):ℚ) ≤ |signed e S c fit σ marks q| ∧
      N ≤ 102400000*margin (N/20) (widths q)*(widths q).sqrt := by
  let k := N/20
  let W (q : Option Q) : ℕ := q.elim 1 widths
  let m (q : Option Q) := margin k (W q)
  have all (q : Option Q) : 0<W q ∧ W q≤Fintype.card (Option Q) := by
    cases q with
    | none => simp [W]
    | some q => exact wp q
  have ready' (q) := ready (all q).1 (all q).2 room
  letI : Nonempty E := ⟨(Classical.arbitrary S).val⟩
  have pos : (0:ℚ)<Fintype.card E := by exact_mod_cast Fintype.card_pos
  have frac : (99/100:ℚ) ≤ fraction S := by
    apply (div_le_div_iff₀ (by norm_num) pos).mpr
    exact_mod_cast (mass.trans_eq (Nat.mul_comm ..))
  have sq : 9/10 ≤ (fraction S)^2 := (by norm_num : (9/10:ℚ)≤(99/100)^2).trans
      ((sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℚ)≤99/100).trans frac)).mpr frac)
  have size : (1/2:ℚ)*k+3*m none ≤ k*(fraction S)^2 := by
    have cap : 10*m none≤k := calc
      _ ≤ denominator (W none)*m none := Nat.mul_le_mul_right _ (show 10≤denominator 1 by decide)
      _ = m none*denominator (W none) := Nat.mul_comm ..
      _ ≤ k := Nat.div_mul_le_self ..
    have h : 10*(m none:ℚ)≤k := by exact_mod_cast cap
    linarith only [h,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α:=ℚ) k)]
  have signed_ (q : Q) : 4*(m (some q):ℚ)≤k*(fraction S)^2*
      |mean (fun x:S=>b x*PairBias.centered (fun y:S=>c q y.val) x)| := by
    apply (tightened k (widths q)).trans
    have d : (2/3:ℚ)*k≤ k*(fraction S)^2 := by
      rw [mul_comm (2/3:ℚ)];exact mul_le_mul_of_nonneg_left ((by norm_num : (2/3:ℚ)≤9/10).trans sq) (Nat.cast_nonneg _)
    exact mul_le_mul d (common q) (by have:=CommonBias.scale_pos (widths q);positivity) (by positivity)
  obtain ⟨σ,marks,count,signed⟩ := select e S b c bb (by omega) (show 6*k≤N by dsimp [k];omega) m
    (fun q=>(ready' q).2.1) (fun q=>(ready' q).2.2.1) size signed_
  exact ⟨σ,marks,count,fun q=>⟨signed q,floor_margin large (wp q).1 (wp q).2 room⟩⟩

#print axioms eventually_room
#print axioms floor_margin
#print axioms attain

end Paper7.PermissionQuadSchedule
