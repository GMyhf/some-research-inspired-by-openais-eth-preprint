import T2RightModeFee
import T2RightModeFeeGroup
import T2RightSourceSyntax
import HighResidualDegree

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open SharpETH.Compact
open NativeIncidenceEnvelope (scope)
open NativeBucket.Width.NativeModeMetadata
open NativeBucket.Width.Menu (sAt)
open scoped BigOperators

/-- Canonical compact mode metadata and actual raw residual branch agree on
one column count; there is no new residual degree hypothesis. -/
theorem measured_residual_right_width (x : BareParityInput)
    (h : x.scoped.high → Bool) (a : Environment)
    (same : a.m.a.q = x.scoped.launch.modeQuery h) (g : Fin a.m.a.J) :
    (a.m.group true g (fun _ => false)).totalWidth ≤
      (rightSourceBucket (a.inp g)).varsBlock.b*x.scoped.cutJob.cut := by
  apply actual_right_width_by_col_degree
  have t (q : NativeIncidenceEnvelope.Query)
      (eq : q=x.scoped.launch.modeQuery h) :
      ∀ v : Fin q.n, (q.rows.filter (fun r=>decide (v∈scope r))).length ≤ x.scoped.cutJob.cut := by
    subst q
    intro v
    exact measured_low_degree x h v
  exact t a.m.a.q same

/-- Remove residual syntax, incidence count and degree advice from the
charged real fee. Remaining inequalities concern the actual block sizes,
the source parser bounds, and the measured mode-vector cutoff. -/
theorem residual_positive_mode_fee (x : BareParityInput) (h : x.scoped.high → Bool)
    (a : Environment) (same : a.m.a.q = x.scoped.launch.modeQuery h)
    {n K A C c k L : Nat}
    (syntaxBound : QuerySyntax x.q k L)
    (hn : 20 ≤ n) (positiveE : 0 < a.graph.E)
    (hJ : a.m.a.J*a.m.a.J ≤ A*n) (hK : K ≤ C*n)
    (hmode : (∑ q, a.m.d q) ≤ K)
    (hinc : a.m.a.q.rows.length*(L*k) ≤ K*(Nat.clog 2 n)^c)
    (hleft : ∀ g : Fin a.m.a.J, (leftSourceBucket (a.inp g)).rowsBlock.b*(L*k) ≤
      Nat.ceil (((n : ℝ)*SharpETH.officialDensity n)^(9/10 : ℝ)))
    (hright : ∀ g : Fin a.m.a.J, (rightSourceBucket (a.inp g)).varsBlock.b*x.scoped.cutJob.cut ≤
      Nat.ceil (((n : ℝ)*SharpETH.officialDensity n)^(9/10 : ℝ))) :
    Paper7.CircuitBlocks.fee a.graph.E (Paper7.NativeDfsActive.History.maximum a.graph) ≤
      (2*((A+C*(c+3)+2 : Nat) : ℝ)*Real.sqrt 10)*SharpETH.generalScale n := by
  have syn := actual_residual_sourceSyntax x h a k L same syntaxBound
  apply actual_positive_mode_fee_at_density a hn positiveE hJ hK hmode
  · exact (actual_total_slot_capacity_by_syntax a k L syn).trans hinc
  · intro s g
    cases s
    · exact (actual_left_width_by_syntax a g k L syn).trans (hleft g)
    · exact (measured_residual_right_width x h a same g).trans (hright g)

#print axioms measured_residual_right_width
#print axioms residual_positive_mode_fee
end SharpETH.HighLaunch
