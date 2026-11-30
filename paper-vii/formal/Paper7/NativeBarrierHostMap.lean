import Paper7.NativeBarrierHost
import Paper7.NativeLocalDeformation

/-! Mapping the integral barrier host gives the actual finite-ring
host on the identical physical seats. The whole local polynomial,
including every derivative coefficient, commutes with this map. -/
noncomputable section
namespace Paper7.NativeBarrierHost
open NativeNetwork NativePackets NativeBarrier NativeBarrierSeats NativeCauchy NativeDeformation
open SourceSeats Polynomial
open scoped BigOperators Polynomial

variable {I R S:Type} [Fintype I] [CommRing R] [CommRing S] {k r b:ℕ}
  (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R) (φ:R→+*S)

omit [Fintype I] in
theorem row_map (e:Wires γ copies) (x:Bool):
    φ (row (R:=R) γ copies switch e x)=row (R:=S) γ copies switch e x:=by
  rcases e with i|i|j
  · cases h:switch i <;> cases x <;> simp [row,h]
    exact map_ofNat φ 2
  · cases h:switch i <;> cases x <;> simp [row,h]
    exact map_ofNat φ 2
  · exact map_one φ

theorem left_map (y:Y (packing γ copies switch T).P):
    φ (leftValue (packing γ copies switch T) y)=
      leftValue (packing γ copies switch (φ∘T)) y:=by
  classical
  change φ (∏e:Wires γ copies,row γ copies switch e (rowBits (packing γ copies switch T) y e))=_
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro e _
  exact row_map γ copies switch φ e _

theorem right_map (x:Xbits (packing γ copies switch T).P):
    φ (rightValue (packing γ copies switch T) x)=
      rightValue (packing γ copies switch (φ∘T)) x:=by
  classical
  unfold rightValue
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro v _
  cases v with
  | inl u=>rfl
  | inr j=>
    change φ (if _ then (1:R) else 0)=if _ then (1:S) else 0
    rw [apply_ite φ,map_one,map_zero]
    rfl

theorem polynomial_map (κ:TruncatedProbeMenu.Base→+*R) (t:FinitePrecision.Word ((k+1)+1)):
    (NativeLocalDeformation.polynomial (packing γ copies switch T) t).map φ=
      NativeLocalDeformation.polynomial (packing γ copies switch (φ∘T)) t:=by
  have odd_:IsUnit (oddDen (origin (k+1)):R):=by
    simpa only [map_intCast] using (base_odd _ (denominator_odd_part (origin (k+1)))).map κ
  change (mapRingHom φ) (deformation (packing γ copies switch T).P _ _ _)=
    deformation (packing γ copies switch T).P _ _ _
  rw [deformation_map]
  simp only [Function.comp_def,coe_mapRingHom,Polynomial.map_C,map_local φ _ _ _ odd_]
  rw [show (fun x=>C (φ (leftValue (packing γ copies switch T) x)))=
    (fun x=>C (leftValue (packing γ copies switch (φ∘T)) x)) from
      funext (fun x=>congrArg C (left_map γ copies switch T φ x))]
  rw [show (fun x=>C (φ (rightValue (packing γ copies switch T) x)))=
    (fun x=>C (rightValue (packing γ copies switch (φ∘T)) x)) from
      funext (fun x=>congrArg C (right_map γ copies switch T φ x))]
  rfl

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.polynomial_map
