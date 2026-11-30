import Paper7.AlgebraPacketReduction

/-! An actual ring equivalence transports the total inverse, including
nonunits. Thus every original packet factor is transported without an
extra mode-count or nilpotence assumption. -/
namespace Paper7.NativeCauchyEquivalence
open NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows FinitePrecision
open scoped BigOperators

theorem inverse_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S) (x:R):
    φ (Ring.inverse x)=Ring.inverse (φ x):=by
  classical
  by_cases unit:IsUnit x
  · exact NativeCongruence.inverse_map φ.toRingHom x unit
  · have notUnit:¬IsUnit (φ x):=by
      intro h
      apply unit
      have hh:IsUnit (φ.symm (φ x)):=h.map φ.symm.toRingHom
      simpa only [RingEquiv.symm_apply_apply] using hh
    rw [Ring.inverse_non_unit x unit,map_zero,Ring.inverse_non_unit (φ x) notUnit]

theorem probe_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {m:ℕ} (o t q:Word m) (z:R):φ (probe R o t q z)=probe S o t q (φ z):=by
  simp only [probe,map_mul,map_prod,map_add,map_natCast,map_intCast,inverse_map]

theorem mode_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {m:ℕ} (o t q:Word m) (step k:ℕ) (z:R):φ (mode o t q step k z)=mode o t q step k (φ z):=by
  simp only [mode,NativeCauchy.ratio,map_mul,map_pow,map_natCast,probe_map,inverse_map,
    deltaUnit,map_add,map_intCast]

theorem local_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (X:Cols L p g→Bool):
    φ (localVal L s t z p g i X)=localVal L s t (φ z) p g i X:=by
  simp only [localVal,tileValue,weights,map_sum,apply_ite φ,map_mul,probe_map,map_zero,bitR,map_one]

theorem target_map {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B d groups K:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (u:Target s p g d K):
    φ (targetCoeff L s small t z p g i u)=targetCoeff L s small t (φ z) p g i u:=by
  exact mode_map φ _ _ _ _ _ z

#print axioms inverse_map
#print axioms probe_map
#print axioms mode_map
#print axioms local_map
#print axioms target_map
end Paper7.NativeCauchyEquivalence
