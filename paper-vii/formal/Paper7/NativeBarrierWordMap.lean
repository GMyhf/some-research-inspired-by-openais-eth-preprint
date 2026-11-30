import Paper7.NativeBarrierHostMap
import Paper7.NativeBarrierTable
import Paper7.NativeWordJetCoordinates
import Paper7.AlgebraPermissionJetRingRegisters
import Paper7.AlgebraNativeFiniteOrder

/-! The actual finite word host is the quotient of the integral host
on the same seats. Its complete chart coordinates are reductions of
the original integral coefficients in the original two-level basis. -/
noncomputable section
namespace Paper7.NativeBarrierWord
open Polynomial NativeBarrier NativeBarrierHost PermissionJetRingRegisters
open scoped Polynomial

theorem table_polynomial_map {R S:Type} [CommRing R] [CommRing S]
    (φ:R→+*S) (κ:TruncatedProbeMenu.Base→+*R) {h k c:ℕ}
    (γ:SourceSeats.Word (k+1) 64) (copies:Ports h↪Fin c) (switch:Ports h→Bool)
    (t:FinitePrecision.Word ((k+1)+1)):
    (NativeLocalDeformation.polynomial (packing γ copies switch (NativeBarrier.table R h)) t).map φ=
      NativeLocalDeformation.polynomial (packing γ copies switch (NativeBarrier.table S h)) t:=by
  have tables:φ∘NativeBarrier.table R h=NativeBarrier.table S h:=by
    funext x
    exact map_natCast φ _
  have same:=NativeBarrierHost.polynomial_map γ copies switch (NativeBarrier.table R h) φ κ t
  rw [tables] at same
  exact same

variable (f:TruncatedProbeMenu.Base[X])

def quotient (w ell:ℕ):NativeOrder.Coeff f ell→+*AlgebraWord f w ell:=
  (NativeWordJet.equiv (AdjoinRoot f) w ell).toRingHom.comp
    (NativeWords.reduce (NativeOrder.Coeff f ell) w)

theorem table_map (w ell h:ℕ):
    quotient f w ell ∘ NativeBarrier.table (NativeOrder.Coeff f ell) h=
      NativeBarrier.table (AlgebraWord f w ell) h:=by
  funext x
  exact map_natCast (quotient f w ell) _

theorem chart_map {h k c:ℕ} (w ell:ℕ)
    (γ:SourceSeats.Word (k+1) 64) (copies:Ports h↪Fin c) (switch:Ports h→Bool)
    (t:FinitePrecision.Word ((k+1)+1)):
    (NativeLocalDeformation.polynomial
      (packing γ copies switch (NativeBarrier.table (NativeOrder.Coeff f ell) h)) t).map
      (quotient f w ell)=
    NativeLocalDeformation.polynomial
      (packing γ copies switch (NativeBarrier.table (AlgebraWord f w ell) h)) t:=by
  exact table_polynomial_map (quotient f w ell)
    (algebraMap TruncatedProbeMenu.Base (NativeOrder.Coeff f ell)) γ copies switch t

theorem array_quotient (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell:ℕ) (x:NativeOrder.Coeff f ell) (j:Fin ell) (i:Fin (n+1)):
    array f hm degree (quotient f w ell x) j i=
      TruncatedProbeMenu.reduce w
        ((NativeOrder.twoBasis hm (by omega) ell).repr x ((finCongr degree).symm i,j)):=by
  rw [component]
  change NativeFinite.coord (PermissionCompanionPolynomial.basis f hm degree) w
    (MainReconstruction.readJet ell j
      (NativeWordJet.equiv (AdjoinRoot f) w ell
        (NativeWords.reduce (NativeOrder.Coeff f ell) w x))) i=_
  rw [NativeWordJet.original_coordinate]
  exact NativeCount.coord_reduce (NativeOrder.twoBasis hm (by omega) ell) w _ x

theorem chart_coordinate (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {h k c:ℕ} (w ell:ℕ)
    (γ:SourceSeats.Word (k+1) 64) (copies:Ports h↪Fin c) (switch:Ports h→Bool)
    (t:FinitePrecision.Word ((k+1)+1)) (d:ℕ) (j:Fin ell) (i:Fin (n+1)):
    array f hm degree
      ((NativeLocalDeformation.polynomial
        (packing γ copies switch (NativeBarrier.table (AlgebraWord f w ell) h)) t).coeff d) j i=
      TruncatedProbeMenu.reduce w
        ((NativeOrder.twoBasis hm (by omega) ell).repr
          ((NativeLocalDeformation.polynomial
            (packing γ copies switch (NativeBarrier.table (NativeOrder.Coeff f ell) h)) t).coeff d)
          ((finCongr degree).symm i,j)):=by
  have same:=congrArg (fun P:Polynomial (AlgebraWord f w ell)=>P.coeff d)
    (chart_map f w ell γ copies switch t)
  dsimp only at same
  rw [coeff_map] at same
  rw [←same]
  exact array_quotient f hm degree w ell _ j i

end Paper7.NativeBarrierWord
#print axioms Paper7.NativeBarrierWord.chart_coordinate
