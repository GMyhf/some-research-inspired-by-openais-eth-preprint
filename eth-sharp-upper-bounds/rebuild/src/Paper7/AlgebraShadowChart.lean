import Paper7.AlgebraExactFrame
import Paper7.AlgebraPacketReduction

/-! Integral local-chart polynomials for the genuine full graph
deformation, over any old table order. A complete ring map identifies
them with the localizations of the characteristic-zero polynomial. -/

namespace Paper7.NativeShadow

open NativeNetwork NativePackets NativeDeformation NativeMesh NativeCauchy NativePole ModeLabels
open TruncatedProbeMenu Polynomial Finset
open scoped Polynomial BigOperators

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
variable {a u B : ℕ} {N:Net A} (F:Packing N a B)

theorem active (t:Points a u) : Active (level (origin a) t.val) t.val := by
  let i:=level (origin a) t.val
  have lv : i=padicValInt 2 (node (origin a) t.val) := NativeLoss.level_symm _ _
  have nz : node (origin a) t.val≠0:=gap_ne t.property.1
  have div : (2:ℤ)^i∣node (origin a) t.val := lv ▸ padicValInt_dvd (p:=2) _
  obtain ⟨d,hd⟩:=div
  have odd : Odd d := by
    apply Int.not_even_iff_odd.mp
    intro even
    have over : (2:ℤ)^(i+1)∣node (origin a) t.val := by
      rw [hd,pow_succ];exact mul_dvd_mul_left _ even.two_dvd
    have h := (padicValInt_dvd_iff (p:=2) (i+1) (node (origin a) t.val)).mp over
    omega
  obtain ⟨k,hk⟩:=odd
  exact ⟨k,by rw [hd,hk]⟩

noncomputable def localPoly (t:Points a u) : A[X] :=
  deformation F.P (C ∘ leftValue F) (C ∘ rightValue F)
    (fun _ i j=>localKernel A (origin a) t.val (address F.P i j))

noncomputable def globalPoly (ι:A→+*R) : R[X] :=
  deformPoly F.P (ι ∘ leftValue F) (ι ∘ rightValue F)

theorem local_eval (t:Points a u) (z:A) : (localPoly F t).eval z=
    deformation F.P (leftValue F) (rightValue F) (weights F.P t.val z) := by
  change (evalRingHom z) (deformation F.P _ _ _)=_
  rw [deformation_map]
  simp only [Function.comp_def,coe_evalRingHom,eval_C,←probe_eval]
  rfl

theorem local_global (ι:A→+*R) (κ:Base→+*A) (t:Points a u) :
    (localPoly F t).map ι=NativeHermite.chart (value t) (period a) (globalPoly F ι) := by
  have K (q:FinitePrecision.Word (a+1)) :
      (localKernel A (origin a) t.val q).map ι=
        ((original (origin a) q).map (algebraMap ℚ R)).comp
          (C (algebraMap ℚ R (value t))+C (algebraMap ℚ R (period a))*X) := by
    have H:=congrArg (Polynomial.map (algebraMap ℚ R)) (original_at_chart (origin a) t.val q)
    have qa : IsUnit (oddDen (origin a):ℚ) := by
      simpa only [map_intCast] using (base_odd _ (denominator_odd_part (origin a))).map rationalMap
    have hA : IsUnit (oddDen (origin a):A) := by
      simpa only [map_intCast] using (base_odd _ (denominator_odd_part (origin a))).map κ
    simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      Nat.cast_pow,Nat.cast_ofNat,map_local (algebraMap ℚ R) _ _ _ qa] at H
    rw [map_local ι _ _ _ hA];exact H.symm
  let Q : R[X]:=C (algebraMap ℚ R (value t))+C (algebraMap ℚ R (period a))*X
  change (mapRingHom ι) (deformation F.P _ _ _)= (compRingHom Q) (deformation F.P _ _ _)
  rw [deformation_map,deformation_map]
  simp only [coe_mapRingHom,coe_compRingHom,Function.comp_def,Polynomial.map_C,C_comp,K,Q]

theorem origin_value (ι:A→+*R) : (globalPoly F ι).eval 0=ι (contraction N) := by
  rw [globalPoly,at_origin F.P F.M]
  change (∑x:Xbits F.P,ι _*ι _)=_
  simp_rw [←map_mul]
  rw [←map_sum]
  exact congrArg ι (packing_value F)

#print axioms active
#print axioms local_eval
#print axioms local_global
#print axioms origin_value

end Paper7.NativeShadow
