import Paper7.AlgebraAdaptivePureArcs
import Paper7.AlgebraAdaptiveFourKept

/-! Finite original weak-four-block room estimates, including the true
forbidden arcs induced by completed zero permission bundles. -/
namespace Paper7.AdaptivePureArcs
open Finset CopyCuts TourSampling PermissionBundleFrame PermissionPhysicalSecret
  PermissionSecretTour PermissionSecretThreshold PermissionSecretSurvivors PermissionPureVertices
open scoped Classical BigOperators
variable {N K : ℕ}

noncomputable def forbidden (s : Frame (Edge N) K) (z : CycleCompletion.Spanning (Fin N))
    (B : Finset (Fin N)) : Finset (Arrow (Fin (Fintype.card (Pure B)))) :=
  univ.filter (fun a => physical N (arcs B a) ∈ prohibited s z)

theorem forbidden_card (s : Frame (Edge N) K) (z : CycleCompletion.Spanning (Fin N))
    (B : Finset (Fin N)) : (forbidden s z B).card ≤ (prohibited s z).card := by
  let f (a : forbidden s z B) : prohibited s z :=
    ⟨physical N (arcs B a.val),(mem_filter.mp a.property).2⟩
  have inj : Function.Injective f := fun a b h =>
    Subtype.ext ((arcs B).injective ((physical N).injective (congrArg Subtype.val h)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem forbidden_cost (s : Frame (Edge N) K) (z : CycleCompletion.Spanning (Fin N))
    (B : Finset (Fin N)) (positive : 0 < K)
    (reads : scale*(domain s).card ≤ N*(N-1)*K) :
    scale*(forbidden s z B).card ≤ N*(N-1) := by
  have neg : (prohibited s z).card ≤ (closed s).card := by
    unfold prohibited
    rw [card_map]
    exact card_filter_le ..
  have edge := (Nat.mul_le_mul_left scale (full_count s)).trans reads
  rw [←Nat.mul_assoc] at edge
  have lim : scale*(closed s).card ≤ N*(N-1) := Nat.le_of_mul_le_mul_right edge positive
  exact (Nat.mul_le_mul_left scale ((forbidden_card s z B).trans neg)).trans lim

theorem pure_size (B : Finset (Fin N)) (large : 2000 ≤ N)
    (reserve : PermissionPureVertices.beta*B.card ≤ 1010*N) :
    1000 ≤ Fintype.card (Pure B) ∧ N ≤ 2*Fintype.card (Pure B) ∧
      N ≤ 10*(Fintype.card (Pure B)/4) := by
  have bound : B.card ≤ N := by simpa only [Fintype.card_fin] using card_le_univ B
  rw [pure_card]
  unfold PermissionPureVertices.beta at reserve
  omega

theorem sampling_room {n k f q : ℕ} (large : 1000 ≤ n) (half : N ≤ 2*n)
    (blocks : N ≤ 10*k) (positive : 0 < k)
    (cost : scale*f ≤ N*(N-1)) (cuts : 1000000*q ≤ N) :
    (82500:ℚ)*q/k + 1200*f/((n:ℚ)*(n-1)) < 1 := by
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have kp : (0:ℚ) < k := by exact_mod_cast positive
  have high : N*(N-1) ≤ (2*n)*(2*n) :=
    Nat.mul_le_mul half ((Nat.sub_le N 1).trans half)
  have shape : (2*n)*(2*n) ≤ 8*n*(n-1) := by
    have sub := Nat.sub_add_cancel (by omega : 1 ≤ n)
    nlinarith
  have charged := cost.trans (high.trans shape)
  unfold scale at charged
  have chargeQ : (1000000000000:ℚ)*f ≤ 8*n*(n-1) := by
    have h : (1000000000000:ℚ)*f ≤ 8*n*((n-1:ℕ):ℚ) := by exact_mod_cast charged
    simpa only [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using h
  have largeQ : (1000:ℚ) ≤ n := by exact_mod_cast large
  have minor : (1200:ℚ)*f/((n:ℚ)*(n-1)) ≤ 1/1000 := by
    apply (div_le_iff₀ (mul_pos np (by linarith only [largeQ]))).mpr
    nlinarith only [chargeQ,show (0:ℚ) ≤ f by positivity]
  have roomQ : (1000000:ℚ)*q ≤ 10*k := by exact_mod_cast cuts.trans blocks
  have major : (82500:ℚ)*q/k ≤ 9/10 := by
    apply (div_le_iff₀ kp).mpr
    nlinarith only [roomQ,show (0:ℚ) ≤ q by positivity]
  linarith only [major,minor]

#print axioms forbidden_card
#print axioms forbidden_cost
#print axioms pure_size
#print axioms sampling_room
end Paper7.AdaptivePureArcs
