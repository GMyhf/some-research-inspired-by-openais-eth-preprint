import Paper7.OrdinaryMenuMarkerPhysical
import Paper7.OrdinaryMenuMarkerVariance
/-! Recover each tested pair of marker names from the actual retained
row and its optional in-packet shifted column. No cyclic wrapping is
performed. The finite search uses each surviving address once. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows
open scoped Classical
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R} {bits:Fin n→Bool} (F:Packing (host N bits) a B) (O:Ownership F d r)
  (t:FinitePrecision.Word (a+1)) (g:Fin r)

local notation "L" => O.tiles
def leftWire (v:Position O.tiles g):(host N bits).E:=F.rowWire ⟨v.1,O.tiles.rowAt v.1 ⟨g,v.2⟩⟩
def colWire (v:Position O.tiles g) (j:Cols L v.1 g):(host N bits).E:=F.colWire ⟨v.1,O.tiles.colAt v.1 ⟨g,j.1,j.2⟩⟩
def next (v:Position O.tiles g):Option (Cols L v.1 g):=
  if e:∃j,MenuRows.Hit L t v.1 g v.2 j then some (Classical.choose e) else none
theorem next_iff (v:Position O.tiles g) (j:Cols L v.1 g):next F O t g v=some j ↔ MenuRows.Hit L t v.1 g v.2 j:=by
  unfold next;by_cases e:∃j,MenuRows.Hit L t v.1 g v.2 j
  · rw [dif_pos e];simp only [Option.some.injEq]
    exact ⟨fun eq=>eq ▸ Classical.choose_spec e,fun h=>MenuRows.hit_unique L t v.1 g v.2 (Classical.choose_spec e) h⟩
  · rw [dif_neg e];exact ⟨fun h=>by contradiction,fun h=>False.elim (e ⟨j,h⟩)⟩
def nextWire (v:Position O.tiles g):Option (host N bits).E:=(next F O t g v).map (colWire F O g v)

theorem left_injective:Function.Injective (leftWire F O g):=by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq_
  have e:=F.rowWire.injective eq_
  have pp:=congrArg Sigma.fst e;change p=q at pp;subst q
  have v: O.tiles.rowAt p ⟨g,i⟩=O.tiles.rowAt p ⟨g,j⟩:=eq_of_heq (Sigma.mk.inj_iff.mp e).2
  have ij:i=j:=eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.rowAt p).injective v)).2
  subst j;rfl

theorem next_injective {u v:Position O.tiles g} {z:(host N bits).E} (hu:nextWire F O t g u=some z) (hv:nextWire F O t g v=some z):u=v:=by
  rcases u with ⟨p,i⟩;rcases v with ⟨q,j⟩
  rcases Option.map_eq_some_iff.mp hu with ⟨a,ha,pz⟩
  rcases Option.map_eq_some_iff.mp hv with ⟨b,hb,qz⟩
  have eq_:=F.colWire.injective (pz.trans qz.symm)
  have pp:=congrArg Sigma.fst eq_;change p=q at pp;subst q
  have cs:O.tiles.colAt p ⟨g,a.1,a.2⟩=O.tiles.colAt p ⟨g,b.1,b.2⟩:=eq_of_heq (Sigma.mk.inj_iff.mp eq_).2
  have x:=(next_iff F O t g ⟨p,i⟩ a).mp ha;have y:=(next_iff F O t g ⟨p,j⟩ b).mp hb
  unfold MenuRows.Hit at x y;dsimp only at x y;rw [cs] at x
  have same:F.P.rowSlot p (O.tiles.rowAt p ⟨g,i⟩)=F.P.rowSlot p (O.tiles.rowAt p ⟨g,j⟩):=by apply Fin.ext;omega
  have jj:i=j:=eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.rowAt p).injective (F.P.row_inj p same))).2
  subst j;rfl

theorem different (nonzero:node (origin a) t≠0) (v:Position O.tiles g):nextWire F O t g v≠some (leftWire F O g v):=by
  intro h;rcases Option.map_eq_some_iff.mp h with ⟨j,hj,eq_⟩
  let row:=O.tiles.rowAt v.1 ⟨g,v.2⟩
  have col:O.tiles.colAt v.1 ⟨g,j.1,j.2⟩=F.M.mate v.1 row:=eq_of_heq (Sigma.mk.inj_iff.mp (F.colWire.injective (eq_.trans (F.aligns _ _).symm))).2
  have hit:=(next_iff F O t g v j).mp hj
  unfold MenuRows.Hit at hit;rw [col,F.M.identifies] at hit;exact nonzero (by simpa [row] using hit)
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.next_injective
#print axioms Paper7.OrdinaryMenuMarkers.different
