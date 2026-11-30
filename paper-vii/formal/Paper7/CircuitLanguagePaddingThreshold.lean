import Paper7.CircuitLanguagePaddingDecoder
import Paper7.CircuitLanguagePaddingStrong
import Paper7.CircuitLanguageDecoderValidity

/-! The ordinary fixed-density implication is equivalent to the full
strong NP assertion, for each prescribed positive real exponent. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized Counter ReductionLanguages

theorem decode_polynomial (k : ℕ) : PolyBound (decodeFee k) := by
  have n:=PolyBound.identity
  have m:PolyBound (Padding.originalLength k):=n.dominated (Padding.low_le k)
  have base:=m.add (PolyBound.constant 2)
  have height:=base.pow (k+1)
  have clk : PolyBound (fun n=>PowerCounter.clock (Padding.originalLength k n+2) (k+1)) := by
    apply (((PolyBound.constant (k+1+1)).mul (((PolyBound.constant 10).mul base).add (PolyBound.constant 6))).mul height).dominated
    intro n;exact PowerCounter.clock_bound _ _ (by omega)
  have root_:=RootMachine.polynomial k
  unfold decodeFee scanFee shapeFee rootFee fund compareFee
  repeat' first | exact n | exact m | exact root_ | exact clk | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

theorem isNP (k : ℕ) (L : Language) (member : NP L) : NP (Padding.language k L) := by
  obtain ⟨a,d,bound⟩:=decode_polynomial k
  let reader : Decoder.Optional.Reader:=⟨warm (decode k),port 13,Padding.get k,a,d,by
    intro x;obtain ⟨t,le,rest⟩:=optional_print k x;exact ⟨t,le.trans (bound _),rest⟩⟩
  exact Decoder.Optional.validNP reader L member

def Density (L : Language) (α : ℝ) : Prop :=
  ∀n : ℕ,((Sparse.slice L n).card:ℝ)≤(2:ℝ)^((n:ℝ)^α)

theorem sparse (k : ℕ) (α : ℝ) (pos : 0<α) (le : (((k+1:ℕ):ℝ))⁻¹≤α) (L : Language) :
    Density (Padding.language k L) α := by
  intro n
  apply (Padding.description_density k n L).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  cases n with
  | zero=>rw [Nat.cast_zero,Real.zero_rpow (by positivity : (((k+1:ℕ):ℝ))⁻¹≠0),Real.zero_rpow pos.ne']
  | succ n=>apply Real.rpow_le_rpow_of_exponent_le _ le; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

theorem threshold (α : ℝ) (pos : 0<α) :
    (∀L : Language,NP L→Density L α→Strong L) ↔ StrongNP := by
  constructor
  · intro family L member
    obtain ⟨k,bigger⟩:=exists_nat_gt (α⁻¹)
    have greater : α⁻¹<((k+1:ℕ):ℝ):=by push_cast;linarith
    have sufficient : (((k+1:ℕ):ℝ))⁻¹≤α:=by
      simpa only [inv_inv] using (inv_le_inv₀ (by positivity : (0:ℝ)<((k+1:ℕ):ℝ)) (inv_pos.mpr pos)).2 greater.le
    exact pulls k L (family _ (isNP k L member) (sparse k α pos sufficient L))
  · intro all_ L member _;exact all_ L member
end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.isNP
#print axioms Paper7.CircuitLanguages.Preparation.Padded.threshold
