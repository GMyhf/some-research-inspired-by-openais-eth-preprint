import Paper7.FourCloneMomentAcquisition
import Paper7.FourCloneMomentCrossing
import Paper7.FourCloneMomentKnownColumns

/-! Reuse the same paid physical evaluator on the public all-false file
to obtain the subtracted background. Its unary moments vanish, and
its nonpin tables, port addresses and masses are those of every input. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] {a B r:ℕ} (F:Packing (network G regular R (fun _=>false)) a B)
    (O:Ownership F 0 r) (s:Symbols B r)
theorem zero_sign (t:TileKey B r) (j:Fin (cells G regular (fun _=>false) F O t)):
    signAt G regular (fun _=>false) F O t j=false:=by
  unfold signAt polarity;cases (allPorts G regular (fun _=>false) F O ⟨t,j⟩).1 <;>rfl
theorem zero_background (k:Fin B) (u:Tile 0) (b:ℕ) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    (momentNat G regular (fun _=>false) F O s k u b:ℤ)=known G regular (fun _=>false) F O (k,src s k u,u) b:=by
  rw [tile_identity G regular (fun _=>false) F O s k u miss,background_known G regular (fun _=>false) F O _ b miss]
  simp [zero_sign,bit]
end Paper7.FourCloneMoment.CNF
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF NativeNetwork NativePackets ModeLabels Locations FinitePrecision
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] {a E:ℕ} (id:Fin E≃Wire G) (x:Key G K→Tape a)
variable (σ:V→Bool)
theorem fixed_background (ρ:V→Bool) (t:TileKey (NativePhysicalSlots.Packing.packets (physicalTag G key regular id x)) 64) (b:ℕ):
    known G regular σ (actual (R:=R) G key regular σ id x) (sheet G key regular σ id x) t b=
      known G regular ρ (actual (R:=R) G key regular ρ id x) (sheet G key regular ρ id x) t b:=rfl
theorem public_background (k:Fin (NativePhysicalSlots.Packing.packets (physicalTag G key regular id x))) (u:Tile 0) (b:ℕ)
    (miss:∀v,¬Routing.last_ (actual (R:=R) G key regular (fun _=>false) id x) (pinWire G v)):
    let s:=symbols_ G key regular id x;let ρ:=fun _:V=>false
    (momentNat G regular ρ (actual (R:=R) G key regular ρ id x) (sheet G key regular ρ id x) s k u b:ℤ)=
      known G regular σ (actual (R:=R) G key regular σ id x) (sheet G key regular σ id x) (k,src s k u,u) b:=by
  exact (zero_background G regular _ _ _ k u b miss).trans (fixed_background (R:=R) G key regular id x _ σ _ _)
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.CNF.zero_background
#print axioms Paper7.FourCloneMoment.Label.public_background
