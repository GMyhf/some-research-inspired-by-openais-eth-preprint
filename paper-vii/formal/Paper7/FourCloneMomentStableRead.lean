import Paper7.FourCloneMomentIntegerRows
import Paper7.FourCloneMomentPublicDecoder

/-! A deterministic decoder sorts the physical positions numerically,
builds one signed comparison row per pin, and applies it to its
observed moments. The sorting proof supplies its actual row number;
no permutation chosen from the finite type enters this algorithm. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets ModeLabels Locations SeparatorList
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] {a B r:ℕ} (σ:V→Bool) (F:Packing (network G regular R σ) a B)
  (O:Ownership F 0 r) (s:Symbols B r) (pr:Printed O.tiles s)
def sortedSeats (t:TileKey B r):=
  ((positions G regular σ F O t).orderIsoOfFin rfl).toEquiv
def numbers (t:TileKey B r) (j:Fin (positions G regular σ F O t).card):ℕ:=
  O.tiles.indices t.1 t.2.1 t.2.2 (sortedSeats G regular σ F O t j).val
def publicSeat (v:V):positions G regular σ F O (sourceTile G regular σ F O s v):=
  let t:=sourceTile G regular σ F O s v;let w:=ownerAt G regular σ F O s pr v
  ⟨seatOf G regular σ F O t w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,seat_wire G regular σ F O t w⟩⟩
def rank (v:V):Fin (positions G regular σ F O (sourceTile G regular σ F O s v)).card:=
  (sortedSeats G regular σ F O _).symm (publicSeat G regular σ F O s pr v)
def sortedInterpret (base:Fin r→ℤ) (data:(t:TileKey B r)→Fin (positions G regular σ F O t).card→ℤ) (v:V):Bool:=
  let t:=sourceTile G regular σ F O s v
  check (numbers G regular σ F O t) (base t.2.1) (fun b=>known G regular σ F O t b.val) (data t) (rank G regular σ F O s pr v)
theorem sorted_sign (v:V):
    let t:=sourceTile G regular σ F O s v
    signAt G regular σ F O t (sortedSeats G regular σ F O t (rank G regular σ F O s pr v)).val=σ v:=by
  dsimp only;rw [rank,Equiv.apply_symm_apply];unfold publicSeat;rw [signAt,seat_wire];rfl
theorem original_row (k:Fin B) (u:Tile 0) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    let t:TileKey B r:=(k,src s k u,u);let seq:=sortedSeats G regular σ F O t
    let Y:=fun b:Fin (positions G regular σ F O t).card=>(momentNat G regular σ F O s k u b.val:ℤ)
    check (numbers G regular σ F O t) (baseNat G regular σ F O t.2.1) (fun b=>known G regular σ F O t b.val) Y=
      fun j=>signAt G regular σ F O t (seq j).val:=by
  let t:TileKey B r:=(k,src s k u,u);let seq:=sortedSeats G regular σ F O t
  let lab:=numbers G regular σ F O t;let Z:ℤ:=baseNat G regular σ F O t.2.1
  let sub:=fun b:Fin (positions G regular σ F O t).card=>known G regular σ F O t b.val
  let bits:=fun j=>signAt G regular σ F O t (seq j).val
  have hyp(b:Fin (positions G regular σ F O t).card):(momentNat G regular σ F O s k u b.val:ℤ)=raw lab Z sub (bit ∘ bits) b:=by
    rw [tile_identity G regular σ F O s k u miss,background_known G regular σ F O t b.val miss]
    unfold raw integerMoments;apply congrArg₂ (·+·) rfl;apply congrArg (Z*·)
    rw [←Finset.sum_attach];exact (seq.sum_comp (fun j=>bit (signAt G regular σ F O t j.val)*(O.tiles.indices t.1 t.2.1 t.2.2 j.val:ℤ)^b.val)).symm
  change check lab Z sub _=bits;simp_rw [hyp];apply calculated
  · exact ((O.tiles.indices k t.2.1 u).injective.comp Subtype.val_injective).comp seq.injective
  · exact ne_of_gt (by dsimp only [Z];exact_mod_cast base_positive G regular σ F O t.2.1)
include pr in
theorem from_naturals (miss:∀v,¬Routing.last_ F (pinWire G v)):
    sortedInterpret G regular σ F O s pr (fun g=>(baseNat G regular σ F O g:ℤ))
      (fun t b=>(momentNat G regular σ F O s t.1 t.2.2 b.val:ℤ))=σ:=by
  funext v;let t:=sourceTile G regular σ F O s v
  exact (congrFun (original_row G regular σ F O s t.1 t.2.2 miss) (rank G regular σ F O s pr v)).trans (sorted_sign G regular σ F O s pr v)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.from_naturals
