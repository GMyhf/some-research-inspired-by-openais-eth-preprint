import Paper7.CircuitOracleRelativeOptional
import Paper7.CircuitLanguagePaddingThreshold

/-! In every single fixed oracle, the original positive-density threshold
is equivalent to strong time for every relativized NP language. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity.PaddingTransfer
open Preparation Counter ReductionLanguages Filter

theorem membership (k : ℕ) (L : Language) (member : Complexity.NP A L) : Complexity.NP A (Padding.language k L) := by
  obtain ⟨a,d,bound⟩:=Padded.decode_polynomial k
  let reader : Decoder.Optional.Reader:=⟨warm (Padded.decode k),port 13,Padding.get k,a,d,by
    intro x;obtain ⟨t,le,rest⟩:=Padded.optional_print k x;exact ⟨t,le.trans (bound _),rest⟩⟩
  exact Decoded.valid reader L member

theorem pulls (k : ℕ) (L : Language) (strong : Complexity.Strong A (Padding.language k L)) : Complexity.Strong A L := by
  intro ε pos
  obtain ⟨_,_,S,T,C,solver,one,small⟩:=strong (Padded.power k ε) (Padded.power_pos k ε pos)
  let R:=fun n=>Padded.total k n+1+T (Padding.height k n)
  let M:=Handoff.call (warm (Padded.program k)) (port 13) S
  refine ⟨_,_,M,R,C+1,?_,by linarith,?_⟩
  · intro x
    obtain ⟨t,le,ok,val⟩:=Complexity.pull _ _ _ _ _ _ _ (Padded.printer k) solver x
    exact ⟨t,le,ok,val.trans (Padding.source_iff k L x)⟩
  · filter_upwards [Padded.poly_small (Padded.polynomial k) ε pos,(Padded.heights k).eventually small,eventually_ge_atTop 2] with n prep price enough
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Padded.rescaled k n enough ε pos)
    have query:=price.trans (mul_le_mul_of_nonneg_left h (by linarith))
    change ((Padded.total k n+1+T (Padding.height k n):ℕ):ℝ)≤_
    push_cast
    nlinarith only [prep,query]

theorem threshold (A : Word→Bool) (α : ℝ) (pos : 0<α) :
    (∀L : Language,Complexity.NP A L→Padded.Density L α→Complexity.Strong A L) ↔ U A := by
  constructor
  · intro family L member
    obtain ⟨k,bigger⟩:=exists_nat_gt (α⁻¹)
    have greater : α⁻¹<((k+1:ℕ):ℝ):=by push_cast;linarith
    have sufficient : (((k+1:ℕ):ℝ))⁻¹≤α:=by
      simpa only [inv_inv] using (inv_le_inv₀ (by positivity : (0:ℝ)<((k+1:ℕ):ℝ)) (inv_pos.mpr pos)).2 greater.le
    exact pulls k L (family _ (membership k L member) (Padded.sparse k α pos sufficient L))
  · intro all_ L member _;exact all_ L member

theorem counterexample (A : Word→Bool) (fails : ¬U A) (α : ℝ) (pos : 0<α) :
    ∃L : Language,Complexity.NP A L ∧ Padded.Density L α ∧ ¬Complexity.Strong A L:=by
  by_contra! every
  exact fails ((threshold A α pos).mp every)

end Paper7.CircuitLanguages.Relativized.Complexity.PaddingTransfer
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.PaddingTransfer.threshold
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.PaddingTransfer.counterexample
