import NativeModeFoundation
import T2RightSourceSyntax

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open SharpETH.Compact
open ModeTraversal (BranchInput)
open Paper7.NativeDfsControl.Files

/-- The retained count is taken before high fixing; the query field is the
actual normalized, projected residual query from the chosen assignment. -/
def reachedModeInput (x : BareParityInput) (h : x.scoped.high → Bool) : BranchInput :=
  ⟨x.q.n, x.scoped.launch.modeQuery h, mode_query_width x.scoped.launch h⟩

theorem reached_mode_file (x : BareParityInput) (h : x.scoped.high → Bool) :
    (reachedModeInput x h).file =
      pair (tally x.q.n) (x.scoped.launch.modeQuery h).input ∧
    (reachedModeInput x h).file = x.scoped.launch.request h := by
  exact ⟨rfl, mode_query_file x.scoped.launch h⟩

theorem reached_mode_retained (x : BareParityInput) (h : x.scoped.high → Bool) :
    0 < (reachedModeInput x h).n ∧ (reachedModeInput x h).q.n ≤ x.q.n :=
  ⟨x.positive, (reachedModeInput x h).retained⟩

/-- No statement is restricted to a conveniently chosen mask. Every high
assignment retains the original term bound and can only delete rows. -/
theorem reached_mode_original_caps (x : BareParityInput) (h : x.scoped.high → Bool)
    (k L : Nat) (syn : QuerySyntax x.q k L) (rows : x.q.rows.length ≤ 6*x.q.n) :
    QuerySyntax (reachedModeInput x h).q k L ∧
    (reachedModeInput x h).q.rows.length ≤ 6*(reachedModeInput x h).n := by
  refine ⟨actual_residual_syntax x h k L syn, ?_⟩
  change ((x.scoped.q.rows.map (x.scoped.launch.row h)).filter
    (fun r => !r.isEmpty)).length ≤ 6*x.q.n
  exact (List.length_filter_le ..).trans (by simpa [BareParityInput.scoped,normalizedQuery] using rows)

#print axioms reachedModeInput
#print axioms reached_mode_file
#print axioms reached_mode_retained
#print axioms reached_mode_original_caps
end SharpETH.HighLaunch
