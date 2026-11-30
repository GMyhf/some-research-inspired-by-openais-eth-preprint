import Paper7.FourCloneMomentCrossing
import Paper7.FourCloneMomentDensity
import Paper7.FourCloneMomentPublicDraw
import Paper7.FourCloneMomentPaperSize
import Paper7.NativeGraphPacketGroups

/-! The chosen labels, the vertex incidence file, the padding and all
packet seats now use one and the same deterministic graph-only tape.
The original physical formula size selects the Appendix D scale. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF MainAverage NativePhysicalSlots NativePhysicalSlots.Packing NativeNetwork NativeMersenne.Budget PermissionSchedule
open scoped Classical BigOperators
theorem original_degree (s:ℕ) (large:4≤appendixDepth s):252≤originalDegree s:=by
  let lam:=Nat.clog 2 s
  have h:4≤lam/131072:=large
  have pos:1<s:=by
    by_contra! low;have eq_:=Nat.clog_mono_right 2 low;change lam≤Nat.clog 2 1 at eq_;rw [Nat.clog_one_right] at eq_;omega
  have lo:(2:ℕ)^16≤s:=(Nat.pow_le_pow_right (by decide:0<2) (show 16≤lam-1 by omega)).trans
    ((Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos).le)
  have sq:256≤Real.sqrt (s:ℝ):=(Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast lo)
  have g:1≤(s:ℝ):=by exact_mod_cast pos.le
  have real_:(252:ℝ)≤(s:ℝ)^(9/10:ℝ):=by
    calc _≤Real.sqrt (s:ℝ):=by linarith only [sq]
         _≤_:=by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le g (by norm_num)
  exact_mod_cast real_.trans (Nat.le_ceil ((s:ℝ)^(9/10:ℝ)))
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {M n q k:ℕ}
variable (id:Fin M≃Wire G) (ids:Key G K≃Fin n) (letters:Tape k≃Fin q) (pos:0<q)
variable (pairs:twoPins key) (level:k+1=2*appendixDepth (inputSize G)) (large:4≤appendixDepth (inputSize G))
abbrev draw:=publicSeed G key regular ids letters pos
abbrev tag:=physicalTag G key regular id (draw G key regular ids letters pos)
include pairs level large in
theorem physical:
    (∀c,2*copies (tag G key regular id ids letters pos)≤Seats.firstCount (tag G key regular id ids letters pos) c (mark G id)) ∧
      packets (tag G key regular id ids letters pos)*2^(k+1)≤3*M ∧
      (∀b d j,64*Fintype.card (lane (tag G key regular id ids letters pos) b d j)≤3*M) ∧
      energy (wire G key regular (draw G key regular ids letters pos))≤2*(M:ℚ)*(originalDegree (inputSize G)):=
  by
    have eq_:Fintype.card (Wire G)=M:=(Fintype.card_congr id).symm.trans (Fintype.card_fin _)
    have sched:=schedule G regular large
    dsimp only at sched;rw [←level,eq_] at sched
    have bound:=certified G key regular ids letters pos pairs;rw [eq_] at bound
    obtain ⟨fills,cost⟩:=enough G key regular id _ bound sched.1 sched.2.1 sched.2.2.1
    have degree:(252:ℚ)≤originalDegree (inputSize G):=by exact_mod_cast original_degree (inputSize G) large
    have lower:=energy_nonneg (fun u:V×Fin 4=>wire G key regular (draw G key regular ids letters pos) (selected G u))
    unfold objective at bound
    refine ⟨fills,cost,fun b d j=>(group_size _ b d j).trans cost,?_⟩
    have delta_:=mul_le_mul_of_nonneg_left degree (by positivity:0≤2*(M:ℚ))
    change energy (wire G key regular (publicSeed G key regular ids letters pos))≤_
    change 0≤energy (fun u:V×Fin 4=>wire G key regular (publicSeed G key regular ids letters pos) (selected G u)) at lower
    nlinarith only [lower,bound,delta_]
include pairs level large in
theorem seats_valid {R:Type} [CommRing R] (σ:V→Bool):
    let x:=draw G key regular ids letters pos;let F:=actual (R:=R) G key regular σ id x
    Routing.separate F ∧ (∀v,¬Routing.last_ F (pinWire G v)) ∧
    (∀p b,∃e,Seats.place (tag G key regular id ids letters pos) (mark G id) (Nat.zero_lt_succ k) e=(p,SourceSeats.extreme (k+1) b) ∧ mark G id e=true):=by
  let x:=draw G key regular ids letters pos
  have lim:=(physical G key regular id ids letters pos pairs level large).1
  exact ⟨CNF.separate G regular σ id (rows G key x) (cols G key x) _ lim,
    CNF.pin_off G regular σ id (rows G key x) (cols G key x) _ lim,Seats.all_ends _ _ _ lim⟩
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.physical
#print axioms Paper7.FourCloneMoment.Label.seats_valid
