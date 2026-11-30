import Paper7.FourCloneMomentCertify
import Paper7.FourCloneMomentTileSize
import Paper7.FourCloneMomentPin

/-! Invert the original column-port bijection, so each real
pinned wire is indexed by exactly one packet, group, tile and
position. This grouping retains arbitrary holes and singleton
tiles and uses the packet file's own public order. -/
noncomputable section
namespace Paper7.FourCloneMoment.Locations
open CNF NativePackets NativeNetwork ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B) (O:Ownership F 0 r)
abbrev TileKey (B r:ℕ):=Fin B×Fin r×Tile 0
def cells (t:TileKey B r):ℕ:=O.tiles.cols t.1 t.2.1 t.2.2
def unpack:((t:TileKey B r)×Fin (cells G regular σ F O t))≃((p:Fin B)×(g:Fin r)×(u:Tile 0)×Fin (O.tiles.cols p g u)) where
  toFun z:=⟨z.1.1,z.1.2.1,z.1.2.2,z.2⟩
  invFun z:=⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
def allPorts:((t:TileKey B r)×Fin (cells G regular σ F O t))≃Wire G:=
  ((unpack G regular σ F O).trans (Equiv.sigmaCongrRight O.tiles.colAt)).trans F.colWire
def pinPos (v:V):=(allPorts G regular σ F O).symm (pinWire G v)
def tileOf (v:V):TileKey B r:=(pinPos G regular σ F O v).1
abbrev owners (t:TileKey B r):=({v:V//tileOf G regular σ F O v=t})
def positions (t:TileKey B r):Finset (Fin (cells G regular σ F O t)):=Finset.univ.filter
  (fun j=>∃v,allPorts G regular σ F O ⟨t,j⟩=pinWire G v)
def seatOf (t:TileKey B r) (v:owners G regular σ F O t):Fin (cells G regular σ F O t):=
  Fin.cast (congrArg (cells G regular σ F O) v.property) (pinPos G regular σ F O v.val).2
theorem seat_wire (t:TileKey B r) (v:owners G regular σ F O t):
    allPorts G regular σ F O ⟨t,seatOf G regular σ F O t v⟩=pinWire G v.val:=by
  obtain ⟨v,rfl⟩:=v
  exact (allPorts G regular σ F O).apply_symm_apply _
theorem pins_exact (t:TileKey B r):Fintype.card (owners G regular σ F O t)=(positions G regular σ F O t).card:=by
  let pins:=positions G regular σ F O t;let all_:=allPorts G regular σ F O
  let tab:owners G regular σ F O t→pins:=fun v=>⟨seatOf G regular σ F O t v,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,v.val,seat_wire G regular σ F O t v⟩⟩
  have unique:Function.Injective tab:=by
    intro v w he;apply Subtype.ext;apply Sum.inl.inj
    have loc:seatOf G regular σ F O t v=seatOf G regular σ F O t w:=congrArg Subtype.val he
    exact congrArg Prod.fst ((seat_wire G regular σ F O t v).symm.trans ((congrArg (fun j=>all_ ⟨t,j⟩) loc).trans (seat_wire G regular σ F O t w)))
  have onto:Function.Surjective tab:=by
    intro j
    obtain ⟨v,hv⟩:∃v,all_ ⟨t,j.val⟩=pinWire G v:=(Finset.mem_filter.mp j.property).2
    have pos:pinPos G regular σ F O v=⟨t,j.val⟩:=(congrArg all_.symm hv).symm.trans (all_.symm_apply_apply _)
    let w:owners G regular σ F O t:=⟨v,congrArg Sigma.fst pos⟩
    refine ⟨w,Subtype.ext ?_⟩
    have eq_:=all_.injective ((seat_wire G regular σ F O t w).trans hv.symm)
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq_).2
  exact (Fintype.card_congr (Equiv.ofBijective tab ⟨unique,onto⟩)).trans (Fintype.card_coe _)
theorem count:(∑t:TileKey B r,(positions G regular σ F O t).card)+64=Fintype.card V+64:=by
  simp_rw [←pins_exact G regular σ F O]
  exact Mode.all_queries (tileOf G regular σ F O)
theorem printed_owner (s:Symbols B r) (printed:Printed O.tiles s) (v:V):
    (tileOf G regular σ F O v).2.1=src s (tileOf G regular σ F O v).1 (tileOf G regular σ F O v).2.2:=
  printed.col _ _ _ (pinPos G regular σ F O v).2
theorem packet (v:V):(tileOf G regular σ F O v).1=(F.colWire.symm (pinWire G v)).1:=rfl
end Paper7.FourCloneMoment.Locations
#print axioms Paper7.FourCloneMoment.Locations.count
#print axioms Paper7.FourCloneMoment.Locations.printed_owner
