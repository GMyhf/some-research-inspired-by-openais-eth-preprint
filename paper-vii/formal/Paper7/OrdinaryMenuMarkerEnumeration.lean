import Paper7.OrdinaryMenuMarkerSelection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
/-! Enumerate the real rows and columns by packet, local group and tile
indices. The public search for a shifted column scans the explicit list.
The selected row numbering is the increasing order of the surviving rows. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R} {bits:Fin n→Bool}
variable (F:Packing (host N bits) a B) (O:Ownership F d r) (t:FinitePrecision.Word (a+1)) (g:Fin r)
abbrev coordinates (p:Fin B):Cols O.tiles p g≃Fin (∑u,O.tiles.cols p g u):=finSigmaFinEquiv
def columns (p:Fin B):List (Cols O.tiles p g):=List.ofFn (coordinates F O g p).symm
def lookup (v:Site F O g):Option (Cols O.tiles v.1 g):=(columns F O g v.1).find?
  (fun j=>decide (MenuRows.Hit O.tiles t v.1 g v.2 j))
theorem visits (p:Fin B):(columns F O g p).length≤2^a:=by
  have all_: (columns F O g p).length=Fintype.card (Cols O.tiles p g):=by
    rw [Fintype.card_congr (coordinates F O g p)];simp [columns]
  rw [all_]
  let loc (q:Cols O.tiles p g):Fin (2^a):=F.P.colSlot p (O.tiles.colAt p ⟨g,q⟩)
  have inj:Function.Injective loc:=by
    rintro i j h;exact eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.colAt p).injective (F.P.col_inj p h))).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective loc inj

theorem read_next (v:Site F O g):lookup F O t g v=next F O t g v:=by
  cases search:lookup F O t g v with
  | some j=>
    have h:decide (MenuRows.Hit O.tiles t v.1 g v.2 j)=true:=List.find?_some
      (p:=fun col=>decide (MenuRows.Hit O.tiles t v.1 g v.2 col)) search
    exact ((next_iff F O t g v j).mpr (of_decide_eq_true h)).symm
  | none=>
    cases exists_:next F O t g v with
    | none=>rfl
    | some j=>
      have miss:=List.find?_eq_none.mp search j (List.mem_ofFn.mpr ⟨coordinates F O g v.1 j,Equiv.symm_apply_apply _ _⟩)
      exact False.elim (miss (decide_eq_true ((next_iff F O t g v j).mp exists_)))

def permitted (i:Site F O g):Bool:=
  match leftWire F O g i,(lookup F O t g i).map (colWire F O g i) with
  | .inl _,_=>false
  | .inr _,some (.inl _)=>false
  | .inr _,_=>true

theorem included (i:Site F O g):permitted F O t g i=true ↔ eligible F O t g i:=by
  unfold permitted eligible hardRow hardShift
  rw [read_next];change (match leftWire F O g i,nextWire F O t g i with | .inl _,_=>false | .inr _,some (.inl _)=>false | .inr _,_=>true)=true ↔ _
  cases z:leftWire F O g i <;>cases w:nextWire F O t g i with
  | none=>simp
  | some v=>cases v <;>simp

abbrev axis:Site F O g≃Fin (∑p,O.tiles.rows p g):=finSigmaFinEquiv
def keptIndices:=Finset.univ.filter (fun j=>permitted F O t g ((axis F O g).symm j)=true)
def indexed:Kept F O t g≃↥(keptIndices F O t g):=
  Equiv.subtypeEquiv (axis F O g) (fun i=>by simp only [keptIndices,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,included])
def public_order:Fin (Fintype.card (Kept F O t g))≃Kept F O t g:=
  ((keptIndices F O t g).orderIsoOfFin (by
    rw [Fintype.card_congr (indexed F O t g),Fintype.card_coe])).toEquiv.trans (indexed F O t g).symm

end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.read_next
#print axioms Paper7.OrdinaryMenuMarkers.public_order
