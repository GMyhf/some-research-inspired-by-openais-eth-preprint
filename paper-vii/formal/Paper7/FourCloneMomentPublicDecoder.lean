import Paper7.FourCloneMomentPinDecode

/-! A single public index selects the row of the interpolation matrix that
belongs to the given input vertex. The decoder takes exactly one file of
baseline words and one word for each indexed physical pin position. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] {a B r:ℕ} (σ:V→Bool) (F:Packing (network G regular R σ) a B)
  (O:Ownership F 0 r) (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s)
def sourceTile (v:V):TileKey B r:=
  let t:=tileOf G regular σ F O v;(t.1,src s t.1 t.2.2,t.2.2)
def ownerAt (v:V):owners G regular σ F O (sourceTile G regular σ F O s v):=
  ⟨v,Prod.ext rfl (Prod.ext (printed_owner G regular σ F O s pr v) rfl)⟩
def rowNumber (v:V):Fin (positions G regular σ F O (sourceTile G regular σ F O s v)).card:=
  let t:=sourceTile G regular σ F O s v
  let w:=ownerAt G regular σ F O s pr v
  (enumerate (positions G regular σ F O t)).symm ⟨seatOf G regular σ F O t w,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,seat_wire G regular σ F O t w⟩⟩
theorem row_reads (v:V):
    let t:=sourceTile G regular σ F O s v;let pins:=positions G regular σ F O t
    signAt G regular σ F O t (enumerate pins (rowNumber G regular σ F O s pr v)).val=σ v:=by
  dsimp only
  unfold rowNumber;rw [Equiv.apply_symm_apply,signAt,seat_wire];rfl
include live in
theorem positions_bound (t:TileKey B r):(positions G regular σ F O t).card≤2^a:=by
  have size:=(Mode.tile_size O.tiles t.1 t.2.1 t.2.2 live).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le a 1))
  exact (Finset.card_le_univ _).trans (by simpa [cells] using size)
def getOrder {p:ℕ} (width:2^a≤p) (t:TileKey B r) (b:Fin (positions G regular σ F O t).card):Fin p:=
  ⟨b.val,b.isLt.trans_le ((positions_bound G regular σ F O live t).trans width)⟩
def interpret (base:Fin r→ℤ) (data:(t:TileKey B r)→Fin (positions G regular σ F O t).card→ℤ) (v:V):Bool:=
  let t:=sourceTile G regular σ F O s v;let pins:=positions G regular σ F O t
  let coord:=fun j:Fin pins.card=>O.tiles.indices t.1 t.2.1 t.2.2 (enumerate pins j).val
  usingBase coord (base t.2.1) (fun b=>known G regular σ F O t b.val) (data t) (rowNumber G regular σ F O s pr v)
end Paper7.FourCloneMoment.CNF
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {p a B r:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:V→Bool)
  (F:Packing (network G regular (NativeWord.Root f) σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (separate:Routing.separate F)
  (volume:B*2^a≤3*Fintype.card (Wire G)) (width:7*Fintype.card (Wire G)+2^a*((2^a).log2+1)<p)
omit [DecidableEq V] in
theorem read_limit (room:7*Fintype.card (Wire G)+2^a*((2^a).log2+1)<p):2^a≤p:=
  (Nat.le_mul_of_pos_right (2^a) (Nat.zero_lt_succ ((2^a).log2))).trans ((Nat.le_add_left ..).trans room.le)
def baseWords (g:Fin r):ℤ:=NativeWord.read hf (baselineFile G regular σ F O s live g)
def pinWords (t:TileKey B r) (b:Fin (positions G regular σ F O t).card):ℤ:=
  NativeWord.read hf (singletonFile G regular σ F O s live t.1 t.2.2 (getOrder G regular σ F O live (read_limit G width) t b))
include hd separate volume width in
theorem read_pins (miss:∀v,¬Routing.last_ F (pinWire G v))
    (apart:∀v,let t:=tileOf G regular σ F O v;src s t.1 t.2.2≠dst s t.1 t.2.2):
    interpret G regular σ F O s pr (baseWords G regular hf σ F O s live) (pinWords G regular hf σ F O s live width)=σ:=by
  funext v
  let t:=sourceTile G regular σ F O s v
  obtain ⟨order,fit,_,truth⟩:=measured G regular hf hd σ F O s live pr separate volume width t.1 t.2.2 (apart v) miss
  have same:order=getOrder G regular σ F O live (read_limit G width) t:=
    funext (fun b=>Fin.ext (fit b))
  rw [same] at truth
  exact (congrFun truth (rowNumber G regular σ F O s pr v)).trans (row_reads G regular σ F O s pr v)
theorem order_legal (t:TileKey B r) (b:Fin (positions G regular σ F O t).card)
    (apart:∀v,let t:=tileOf G regular σ F O v;src s t.1 t.2.2≠dst s t.1 t.2.2) (m:ℕ) (positive:0<m):
    let ord:=getOrder G regular σ F O live (read_limit G width) t b
    (∃q:NativeDfsBudget.Original.Screened s 0 p m, NativeDfsBudget.Original.address s q.val=Mode.singleton s t.1 t.2.2 ord) ∧
      ∃q:NativeDfsBudget.Original.Screened s 0 p m, NativeDfsBudget.Original.address s q.val=Mode.baseline s:=by
  let pos:=enumerate (positions G regular σ F O t) b
  obtain ⟨v,here⟩:∃v,allPorts G regular σ F O ⟨t,pos.val⟩=pinWire G v:=(Finset.mem_filter.mp pos.property).2
  have eq_:pinPos G regular σ F O v=⟨t,pos.val⟩:=(congrArg (allPorts G regular σ F O).symm here).symm.trans (Equiv.symm_apply_apply _ _)
  have loc:tileOf G regular σ F O v=t:=congrArg Sigma.fst eq_
  have different:=apart v;dsimp only at different;rw [loc] at different
  exact Mode.legal s t.1 t.2.2 _ different m positive
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.read_pins
#print axioms Paper7.FourCloneMoment.CNF.order_legal
