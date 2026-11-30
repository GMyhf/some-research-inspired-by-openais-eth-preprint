import Paper7.NativeValueModeOriginal
import Paper7.NativeValueModeCut

/-! A real stop address returns the complete running value in the
source lexicographic order, for any public initial group count. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeCut
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
variable {α:Type} (base:α→ModePool.Anchor) (p:(a:α)→(base a).f.Pick)
def before (a:α):(base a).K:=by
  classical
  letI:Fintype (base a).f.Pick:=(base a).pickFin
  exact ∑q:(base a).f.Pick,if ChoiceGrid.Earlier (MenuCodec.positions (base a).f q) (MenuCodec.positions (base a).f (p a)) then (base a).term q else 0
theorem prefix_eq (a:α):ModePool.subtotal base (keep base (stop base p)) a=before base p a:=by
  classical
  letI:Fintype (base a).f.Pick:=(base a).pickFin
  apply Finset.sum_congr rfl;intro q _
  let good:=keep base (stop base p) ⟨a,MenuCodec.code (base a).f q⟩=true
  by_cases h:good
  · rw [if_pos h,if_pos ((original_order base p a q).mp h)]
  · rw [if_neg h,if_neg (fun e=>h ((original_order base p a q).mpr e))]
def raw (a:α):Files.Word:=ModePool.src base (code base (stop base p) (stops base p)) a
def value (a:α):Files.Word:=NativeDfsLeaf.RingFiles.block (base a).v.q.s.scale (base a).v.w (base a).v.ell (before base p a)
theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs base)))):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ OneRound (CountBits.oracle F) (raw base p) (value base p):=by
  obtain ⟨F,mem,h⟩:=ModePool.original base _ _ (membership base (stop base p) (stops base p)) O std roots
  exact ⟨F,mem,h.congr (fun a=>congrArg (NativeDfsLeaf.RingFiles.block _ _ _) (prefix_eq base p a))⟩
theorem ordinary (hyp:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs base)))):
    Prints (raw base p) (value base p):=(ModePool.ordinary base _ _ (membership base (stop base p) (stops base p)) hyp roots).congr
      (fun a=>congrArg (NativeDfsLeaf.RingFiles.block _ _ _) (prefix_eq base p a))
end Paper7.NativeValueOracle.ModeCut
#print axioms Paper7.NativeValueOracle.ModeCut.original
#print axioms Paper7.NativeValueOracle.ModeCut.ordinary
