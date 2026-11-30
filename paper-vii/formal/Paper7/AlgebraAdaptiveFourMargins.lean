import Paper7.AlgebraAdaptiveFourModels
import Paper7.AlgebraSourceFourSchedule

/-! The actual retained physical owners give one simultaneous analysis
partition, with the original inverse-number-of-cuts margin. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts AdaptivePureArcs AdaptiveUnreadCopies TourSampling SourceFourChoices
  PermissionBundleFrame PermissionPhysicalSecret PermissionSecretSurvivors
  CycleCompletion MainAverage AnalysisSplit
open scoped Classical BigOperators
variable {N K : ℕ} {Q : Type} {s : Frame (Edge N) K} {z : Spanning (Fin N)}
  {B : Finset (Fin N)} {c : Q → Port N K → Bool} (W : Witness s z B c)

theorem crossings_eq (reserved : avoided s z ⊆ B) (q : Q) :
    AdaptiveFour.retainedCross (fit B) (AdaptivePureArcs.forbidden s z B)
      (extend (PermissionEligiblePins.eligible (physical N) s B) c W.copy (arcs B) q) W.permutation W.marks =
    AnalysisSplit.crossings (fun q (i : Index W) => c q (pin W reserved (i,false)))
      (fun q (i : Index W) => c q (pin W reserved (i,true))) q := by
  unfold AdaptiveFour.retainedCross AnalysisSplit.crossings
  rw [←sum_indicator_card]
  let C := extend (PermissionEligiblePins.eligible (physical N) s B) c W.copy (arcs B) q
  have coe := Finset.sum_coe_sort (Index W)
    (fun i : Fin (blocks B) => crossing (colors C (project (SourceFourSpread.actual (fit B) i) W.permutation)) (W.marks i))
  change (∑i∈Index W,crossing (colors C (project (SourceFourSpread.actual (fit B) i) W.permutation)) (W.marks i))=_
  rw [←coe]
  apply sum_congr rfl
  intro i _
  change crossing (colors C (project (SourceFourSpread.actual (fit B) i.val) W.permutation)) (W.marks i.val)=_
  unfold crossing
  dsimp only [colors,C]
  rw [colour W reserved q i (false,(W.marks i.val).1),colour W reserved q i (true,(W.marks i.val).2)]
  rfl

theorem crossing_lower (reserved : avoided s z ⊆ B) (large : 2000 ≤ N)
    (reserve : PermissionPureVertices.beta*B.card ≤ 1010*N) (q : Q) :
    (3:ℚ)*N/2000 < AnalysisSplit.crossings
      (fun q (i : Index W) => c q (pin W reserved (i,false)))
      (fun q (i : Index W) => c q (pin W reserved (i,true))) q := by
  have count : (N:ℚ) ≤ 10*blocks B := by exact_mod_cast (pure_size B large reserve).2.2
  have h := W.crossing q
  rw [crossings_eq W reserved q] at h
  linarith only [count,h]

theorem orientation [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (reserved : avoided s z ⊆ B) (reserve : PermissionPureVertices.beta*B.card ≤ 1010*N)
    (funds : 16000000*(Fintype.card Q)^3 ≤ N) :
    ∃ δ : Index W → Bool, ∀ q,
      (SourceFourSchedule.margin N (Fintype.card Q):ℚ) ≤
        |BangCore.dot (vec (fun q (i : Index W) => c q (pin W reserved (i,false)))
          (fun q (i : Index W) => c q (pin W reserved (i,true))) q) (BangCore.bitSign ∘ δ)| := by
  let d := SourceFourSchedule.margin N (Fintype.card Q)
  have positive : 0 < Fintype.card Q := Fintype.card_pos
  have ready := SourceFourSchedule.ready positive funds
  have large : 2000 ≤ N := by omega
  have budget : (2000*Fintype.card Q)*d ≤ N := Nat.mul_div_le N (2000*Fintype.card Q)
  have budgetQ : (2000:ℚ)*Fintype.card Q*d ≤ N := by exact_mod_cast budget
  have lower (q : Q) : (2:ℚ)*d*Fintype.card Q ≤ AnalysisSplit.crossings
      (fun q (i : Index W) => c q (pin W reserved (i,false)))
      (fun q (i : Index W) => c q (pin W reserved (i,true))) q := by
    have h := crossing_lower W reserved large reserve q
    nlinarith only [budgetQ,h,show (0:ℚ) ≤ N by positivity]
  have noise : (Fintype.card Q:ℚ)*Fintype.card (Index W) ≤ (d:ℚ)^2 := by
    have h := (Nat.mul_le_mul_left (Fintype.card Q) (cardinal W)).trans ready.2.2.2.2.1
    exact_mod_cast h
  exact AnalysisSplit.margin _ _ d lower noise

#print axioms crossings_eq
#print axioms crossing_lower
#print axioms orientation
end Paper7.AdaptiveFourBranch
