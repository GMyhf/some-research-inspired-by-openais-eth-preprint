import Paper7.FourCloneMomentRealMass

/-! Every differentiated leg reads either a publicly determined
nonpin column or zero. Enumerate the eligible real row and column
positions of the original packet; an unspecified sign never enters
the resulting bounded-degree numerator. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open FinitePrecision NativeNetwork NativePackets NativeTiles SelectedRows ModeLabels MenuRows Locations
  PermissionUniversalVertex ZeroMode
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (g:Fin r) (miss:∀v,¬Routing.last_ F (CNF.pinWire G v))
def readColumn (p:Fin B) (j:Cols O.tiles p g) (x:ColBits O.tiles g):Bool:=x p j.1 j.2
def priceColumn (p:Fin B) (j:Cols O.tiles p g):ℕ:=CNF.graphMark G reg σ F O (p,g,j.1) j.2
def rowMarginal (p:Fin B) (i:Fin (O.tiles.rows p g)):ℕ:=
  ∑j:Cols O.tiles p g,if Hit O.tiles (Kernel.last a) p g i j then priceColumn G reg σ F O g p j else 0
include miss in
theorem matched (p:Fin B) (i:Fin (O.tiles.rows p g)) (j:Cols O.tiles p g)
    (hit:Hit O.tiles (Kernel.last a) p g i j):
    digitMoment G reg σ F O g (wire G reg σ F O g p i)=priceColumn G reg σ F O g p j:=by
  let t:TileKey B r:=(p,g,j.1)
  let e:=F.colWire ⟨p,O.tiles.colAt p ⟨g,j.1,j.2⟩⟩
  have last_:Routing.last_ F e:=by
    unfold Routing.last_ e;rw [Equiv.symm_apply_apply];exact (Routing.ends F p _ _ hit).2
  have notPin:j.2∉positions G reg σ F O t:=by
    intro yes;obtain ⟨v,h⟩:=(Finset.mem_filter.mp yes).2
    have wire_:e=CNF.pinWire G v:=h
    exact miss v (wire_ ▸ last_)
  change _=CNF.graphMark G reg σ F O t j.2
  rw [←CNF.background_mark G reg σ F O t j.2 notPin miss,digitMoment,←(OldColumns.coords F O g).sum_comp]
  let v:=CNF.atPort G reg σ F O p g j.1 j.2
  change _=Columns.marked (CNF.natWeight G reg σ F O g) v.1 (fun b=>(b v.2).toNat)
  rw [←Columns.one];apply Finset.sum_congr rfl;intro x _
  simp only [natural,Equiv.symm_apply_apply,read,wire,row_physical,route,shifted_hit O.tiles (Kernel.last a) p g i _ j hit]
  rfl
include miss in
theorem row_result (p:Fin B) (i:Fin (O.tiles.rows p g)):
    digitMoment G reg σ F O g (wire G reg σ F O g p i)=rowMarginal G reg σ F O g p i:=by
  by_cases yes:∃j,Hit O.tiles (Kernel.last a) p g i j
  · obtain ⟨j,h⟩:=yes;rw [matched G reg σ F O g miss p i j h,rowMarginal,Finset.sum_eq_single j,if_pos h]
    · intro b _ ne;exact if_neg (fun q=>ne (hit_unique O.tiles _ p g i q h))
    · simp
  · unfold rowMarginal digitMoment
    have none:∀j,¬Hit O.tiles (Kernel.last a) p g i j:=fun j h=>yes ⟨j,h⟩
    have zero (x:ColBits O.tiles g):read G reg σ F O g x (wire G reg σ F O g p i)=false:=by
      unfold read wire;rw [row_physical];exact shifted_missing O.tiles _ p g i _ none
    simp [none,zero]
def physicalMarginal (e:CNF.Wire G):ℕ:=
  ∑p,∑i:Fin (O.tiles.rows p g),if wire G reg σ F O g p i=e then rowMarginal G reg σ F O g p i else 0
include miss in
theorem on_wire (e:CNF.Wire G) (owned:O.rg e.1=g):
    digitMoment G reg σ F O g e=physicalMarginal G reg σ F O g e:=by
  obtain ⟨p,h,i,rfl⟩:=row_rep F O e
  have same:h=g:=(O.row_in p h i).symm.trans owned
  subst h
  rw [row_result G reg σ F O g miss p i,physicalMarginal,Finset.sum_eq_single p,Finset.sum_eq_single i,if_pos rfl]
  · intro j _ hj
    exact if_neg (fun eq_=>hj (eq_of_heq (Sigma.mk.inj (wire_inj G reg σ F O g p p j i eq_)).2))
  · simp
  · intro q _ hq;apply Finset.sum_eq_zero;intro j _
    exact if_neg (fun eq_=>hq (congrArg Sigma.fst (wire_inj G reg σ F O g q p j i eq_)))
  · simp
include miss in
theorem public_value (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
    (k:Fin B) (i:Fin (O.tiles.rows k g)):
    let e:=wire G reg σ F O g k i
    differentiated G reg σ F O s g k i= -((∏v,CNF.graphMass G reg σ F O g v:ℕ):ℚ)+
      DerivativeVertex.fraction (c a)*((physicalMarginal G reg σ F O g e:ℚ)-physicalMarginal G reg σ F O g (e.1,!e.2)):=by
  dsimp only;rw [evaluated G reg σ F O s live pr g sep,CNF.graph_base G reg σ F O g miss]
  let e:=wire G reg σ F O g k i
  rw [on_wire G reg σ F O g miss e (O.row_in k g i),on_wire G reg σ F O g miss (e.1,!e.2) (O.row_in k g i)]
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.public_value
