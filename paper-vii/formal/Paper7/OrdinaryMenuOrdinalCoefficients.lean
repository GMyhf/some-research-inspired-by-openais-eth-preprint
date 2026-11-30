import Paper7.OrdinaryMenuOrdinalObservations
import Paper7.NativeLocalDeformation

/-! The polynomial before evaluation uses the same numbered wires as
the numerical observer. The comparison applies to every actual row and
column tensor prior to summation over the physical assignments. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations
open SourceSeats SourceFilling SourceHost NativePackets NativeNetwork NativeCauchy ModeLabels
open scoped Classical BigOperators Polynomial
variable {a h : ℕ} {U V R S : Type} [Fintype U] [Fintype V] [CommRing R] [CommRing S]
  (own : U×Bool→V) (l : V→Word a 64) (c : U→Word a 64) (T : OrdinaryMenu.Tensors own R)
  (κ : R→+*S)
local notation "N" => OrdinaryMenu.graph (h:=h) own l c T
local notation "G" => OrdinaryMenu.graph (h:=h) own l c (fun v x=>κ (T v x))

theorem lift_row (v : (N).V) (x : (N).E→Bool) : (G).lval v x=κ ((N).lval v x) := by
  rcases v with (v|⟨u,b⟩)|⟨u,b⟩
  · rfl
  · cases b
    · exact (map_one κ).symm
    · change (if x (.inl (.inr (u,true))) then 1 else 0)=κ (if _ then 1 else 0)
      rw [apply_ite κ,map_one,map_zero]
      rfl
  · cases b
    · exact (map_one κ).symm
    · change (if x (.inr (u,true))=MarkerHost.polarity u then 1 else 0)=κ (if _ then 1 else 0)
      rw [apply_ite κ,map_one,map_zero]
      rfl
theorem lift_col (v : (N).W) (x : (N).E→Bool) : (G).rval v x=κ ((N).rval v x) := by
  rcases v with (p|u)|u
  · change (if x (.inl (.inl (p,false)))=x (.inl (.inl (p,true))) then 1 else 0)=κ (if _ then 1 else 0)
    rw [apply_ite κ,map_one,map_zero]
    rfl
  · change (if x (.inl (.inr (u,false)))=x (.inl (.inr (u,true))) then 1 else 0)=κ (if _ then 1 else 0)
    rw [apply_ite κ,map_one,map_zero]
    rfl
  · change (if x (.inr (u,false))=x (.inr (u,true)) then 1 else 0)=κ (if _ then 1 else 0)
    rw [apply_ite κ,map_one,map_zero]
    rfl

variable (names : Order U) (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad own l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))
local notation "F₀" => packed own l c T names ha fit
local notation "F₁" => packed own l c (fun v x=>Polynomial.C (T v x)) names ha fit
theorem coefficients (i : Fin a) (t : FinitePrecision.Word (a+1))
    (φ : TruncatedProbeMenu.Base→+*R) (active : Active i.val t) (j : ℕ) :
    (2:R)^(mass a h/16)∣(NativeLocalDeformation.polynomial F₀ t).coeff j := by
  have lefteq : leftValue F₁=Polynomial.C∘leftValue F₀ := by
    funext y
    simp only [leftValue,Function.comp_apply,map_prod]
    exact Finset.prod_congr rfl (fun v _=>lift_row (h:=h) own l c T Polynomial.C v _)
  have righteq : rightValue F₁=Polynomial.C∘rightValue F₀ := by
    funext x
    simp only [rightValue,Function.comp_apply,map_prod]
    exact Finset.prod_congr rfl (fun v _=>lift_col (h:=h) own l c T Polynomial.C v _)
  have whole_:=completed own l c (fun v x=>Polynomial.C (T v x)) names ha fit i t Polynomial.X
    (Polynomial.C.comp φ) active
  have weights_ : weights (F₁).P t (Polynomial.X:R[X])=fun _ i j=>
      localKernel R (origin a) t (address (F₀).P i j) := by
    funext b i j
    exact MarkedSeats.variable_probe φ _ _ _
  rw [lefteq,righteq,weights_] at whole_
  exact MarkedSeats.coefficient_power _ _ whole_ j

end Paper7.OrdinaryMenuPublic.Observations
#print axioms Paper7.OrdinaryMenuPublic.Observations.coefficients
