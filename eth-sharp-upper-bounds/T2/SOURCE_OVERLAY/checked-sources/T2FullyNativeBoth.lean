import T2RightHighKernelSharp
import T2OuterDispatchSolvedEnvelope
import T2DenseSyntaxTannerAdapter

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SharpETH.Ordinary
open Paper7 NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.HighLaunch

/-- Plug the charged literal high-mask residual evaluator into the same
ordinary outer solver. Only raw words above a fixed numerical cutoff
reach that evaluator; its space bound itself is unconditional. -/
theorem t2_fully_native_both_of_large_realized_syntax
    (k B c : Nat) (hk : 2≤k)
    (syntax_ : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      RawSharpSyntax k B c x) :
    ∃ Z : Routine, SharpCountsBoth k Z := by
  obtain ⟨D,d,N,E,T,W,U,u,V,v,minN,he,tc,wc,run⟩ := actual_high_kernel_sharp k B c
  exact t2_both_at_cutoff_from_reached_residual_only k hk N minN D d T W E he U u V v
    (fun x h hn => tc x (syntax_ x h (minN.trans hn)) hn)
    (fun x _ => wc x)
    (fun x h hn => run x (syntax_ x h (minN.trans hn)) hn)

/-- Explicit structural bridge, without a machine or resource oracle. -/
theorem t2_fully_native_both_of_realized_syntax (k B c : Nat) (hk : 2≤k)
    (syntax_ : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → RawSharpSyntax k B c x) :
    ∃ Z : Routine, SharpCountsBoth k Z :=
  t2_fully_native_both_of_large_realized_syntax k B c hk (fun x h _ => syntax_ x h)

/-- A single fixed ordinary routine has the sharp general-density bound
and all fixed-density bounds, with exact output and the same visited tape
accounting. The syntax implication follows from the actual retained
Tanner source, not an additional premise of the algorithm. -/
theorem t2_fully_native_both (k : Nat) (hk : 2≤k) :
    ∃ Z : Routine, SharpCountsBoth k Z := by
  have positive : 0<k := by omega
  exact t2_fully_native_both_of_large_realized_syntax k (rawTermBudgetCoeff k)
    (rawTermExponent k) hk (fun x h hx => actual_tanner_raw_sharp_syntax k positive x h (by omega))

#print axioms t2_fully_native_both_of_large_realized_syntax
#print axioms t2_fully_native_both_of_realized_syntax
#print axioms t2_fully_native_both
end SharpETH.Ordinary

