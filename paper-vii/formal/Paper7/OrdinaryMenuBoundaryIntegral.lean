import Paper7.AlgebraSeatedWords
import Paper7.NativeLocalDeformation
import Paper7.FinitePrecisionMenuRecovery

/-! The original positive-unit boundary obstruction on its entire
unevaluated kernel polynomial, for arbitrary commutative working rings. -/
noncomputable section
namespace Paper7.SourceSeats.Boundary
open NativeNetwork NativePackets NativeCauchy ModeLabels
open scoped Classical Polynomial BigOperators
variable {a r b : ℕ} {R S : Type} [CommRing R] [CommRing S] (N : Net R) (E : Seat a r b≃N.E)
variable (l : N.V→Word a r) (c : N.W→Word a r)
  (lab : ∀z:Seat a r b,(l (N.left (E z)),c (N.right (E z)))=cell z)
  (pins : ∀q:Cell a r,∀j:Fin b,∀s:Bool,Positive N (E ((q,(j,0)),extreme a s)))
  (φ : TruncatedProbeMenu.Base→+*R) (i : Fin a) (t : FinitePrecision.Word (a+1))
  (active : Active i.val t)

theorem mapped_left (κ : R→+*S) : κ∘leftValue (pack N E)=leftValue (pack (mapNet N κ) E) := by
  funext x;apply map_prod
theorem mapped_right (κ : R→+*S) : κ∘rightValue (pack N E)=rightValue (pack (mapNet N κ) E) := by
  funext x;apply map_prod

include lab pins φ active in
theorem full (z : R) : (2:R)^(r^a*r^a*b)∣deformation (pack N E).P (leftValue (pack N E))
    (rightValue (pack N E)) (weights (pack N E).P t z) := by
  let p := r^a*r^a*b
  let π := NativeWords.reduce R p
  let Q := mapNet N π
  have finite : (2:NativeWords.Word R p)^(p+1)=0 := by
    rw [pow_succ,NativeWords.two_zero,zero_mul]
  have div := probe_power Q E l c lab (fun q j s=>positive_map N π (pins q j s))
    (π.comp φ) i t active (π z) finite
  change (2:NativeWords.Word R p)^p∣_ at div
  rw [NativeWords.two_zero,zero_dvd_iff] at div
  apply (NativeWords.zero_iff R p _).mp
  change π (deformation _ _ _ _)=0
  rw [NativeDeformation.deformation_map,mapped_left,mapped_right]
  have kernel : (fun k i j=>π (weights (pack N E).P t z k i j))=
      weights (pack Q E).P t (π z) := by
    funext k i j;exact NativeReduction.kernel π φ _ _ _ _
  rw [kernel];exact div

include lab pins φ active in
theorem coefficient (j : ℕ) : (2:R)^(r^a*r^a*b)∣(NativeLocalDeformation.polynomial (pack N E) t).coeff j := by
  let C := Polynomial.C (R:=R)
  let Q := mapNet N C
  have value := full Q E l c lab (fun q j s=>positive_map N C (pins q j s))
    (C.comp φ) i t active Polynomial.X
  have kernel : weights (pack Q E).P t (Polynomial.X:R[X])=fun _ i j=>
      localKernel R (origin a) t (address (pack N E).P i j) := by
    funext k i j;exact MarkedSeats.variable_probe φ _ _ _
  rw [←mapped_left N E C,←mapped_right N E C,kernel] at value
  exact MarkedSeats.coefficient_power _ _ value j

end Paper7.SourceSeats.Boundary
#print axioms Paper7.SourceSeats.Boundary.full
#print axioms Paper7.SourceSeats.Boundary.coefficient
