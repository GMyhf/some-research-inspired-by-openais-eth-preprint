import NativeModeABI
import HighResidualDegree
import HighModeSourceABI

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open SharpETH.Compact
open NativeBucket.Width.NativeModeMetadata (Environment SourceSyntax)

/-- Uniform syntax bounds on the genuine serialized parity query. -/
def QuerySyntax (q : NativeIncidenceEnvelope.Query) (k L : Nat) : Prop :=
  (∀ r ∈ q.rows, r.length ≤ L) ∧
  (∀ r ∈ q.rows, ∀ t ∈ r, t.card ≤ k)

private theorem stable_length {V : Type} [DecidableEq V]
    (all before rest : List (Finset V)) :
    (NativeSupportParity.stable all before rest).length ≤ rest.length := by
  induction rest generalizing before with
  | nil => simp [NativeSupportParity.stable]
  | cons r rs ih =>
    by_cases keep : r ∉ before ∧ all.count r % 2 = 1
    · simpa only [NativeSupportParity.stable, if_pos keep,List.length_cons,
        Nat.succ_le_succ_iff] using ih (before ++ [r])
    · simp only [NativeSupportParity.stable,if_neg keep,List.length_cons]
      exact (ih (before ++ [r])).trans (Nat.le_succ _)

private theorem normalized_syntax (a : NativeIncidenceEnvelope.Query) (k L : Nat)
    (bound : QuerySyntax a k L) : QuerySyntax (normalizedQuery a) k L := by
  constructor
  · intro r hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact (stable_length s [] s).trans (bound.1 s hs)
  · intro r hm t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact bound.2 s hs t ((NativeSupportParity.mem_stable s [] s t).mp ht).1

/-- Restriction, parity cancellation, and reindexing can only shrink a
real row's list of monomials. -/
theorem actual_live_row_length_le (q : Query) (h : q.H → Bool) (r : q.Row) :
    (q.row h r).length ≤ r.length := by
  unfold Query.row LiveDomain.normalized
  rw [List.length_map]
  apply (stable_length _ _ _).trans
  change (restrictTerms r (q.T h) (q.F h)).length ≤ r.length
  exact by
    rw [restrictTerms,List.length_map]
    exact List.length_filter_le ..

private theorem measured_residual_syntax (q : Query) (h : q.H → Bool) (k L : Nat)
    (original : QuerySyntax ⟨q.n,q.rows⟩ k L) : QuerySyntax (q.modeQuery h) k L := by
  have source (r : List (Finset (q.live h))) (hr : r ∈ (q.modeQuery h).rows) :
      ∃ s ∈ q.rows, q.row h s = r := by
    change r ∈ (q.rows.map (q.row h)).filter (fun row => !row.isEmpty) at hr
    exact List.mem_map.mp (List.mem_filter.mp hr).1
  constructor
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := source r hr
    exact (actual_live_row_length_le q h s).trans (original.1 s hs)
  · intro r hr t ht
    obtain ⟨s,hs,rfl⟩ := source r hr
    obtain ⟨S,hS,degree⟩ := live_term_width q h s t ht
    exact degree.trans (original.2 s hs S hS)

/-- The real producer's physical residual query has the original syntax caps. -/
theorem actual_residual_syntax (x : BareParityInput) (h : x.scoped.high → Bool) (k L : Nat)
    (original : QuerySyntax x.q k L) :
    QuerySyntax (x.scoped.launch.modeQuery h) k L := by
  apply measured_residual_syntax
  exact normalized_syntax x.q k L original

/-- No per-mode advice or independent local cap is needed: the same
measured residual rows used by the mode inherit the actual raw bounds. -/
theorem actual_residual_sourceSyntax (x : BareParityInput) (h : x.scoped.high → Bool)
    (a : Environment) (k L : Nat) (same : a.m.a.q = x.scoped.launch.modeQuery h)
    (original : QuerySyntax x.q k L) : SourceSyntax a k L := by
  change QuerySyntax a.m.a.q k L
  rw [same]
  exact actual_residual_syntax x h k L original

#print axioms actual_live_row_length_le
#print axioms actual_residual_syntax
#print axioms actual_residual_sourceSyntax
end SharpETH.HighLaunch
