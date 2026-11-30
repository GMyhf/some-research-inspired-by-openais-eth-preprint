import Paper7.FourCloneMomentRouting
import Paper7.FourCloneMomentColumns
/-! Column-local bit coordinates on the real child ports. The original
column tensor is multiplied exactly by the unaries arriving at its own
physical ports. This is an equivalence of all assignments. -/
noncomputable section
namespace Paper7.FourCloneMoment.OldColumns
open NativePackets NativeTiles NativeNetwork PersistedPorts SelectedRows ModeLabels FinitePrecision
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {N:Net R} {a B d r:ℕ} (F:Packing N a B) (O:Ownership F d r) (g:Fin r)
abbrev Old:={v:N.W // O.cg v=g}
abbrev Port (v:N.W):={e:N.E // N.right e=v}
def map_:=Equiv.ofBijective (colFiber F O g) (col_bijective F O g)
def coords:((v:Old F O g)→Port v.val→Bool)≃ColBits O.tiles g where
  toFun x p u j:=let q:=colFiber F O g ⟨p,u,j⟩;x q.1 q.2
  invFun x v e:=let q:=(map_ F O g).symm ⟨v,e⟩;x q.1 q.2.1 q.2.2
  left_inv x:=by funext v e;exact congrArg (fun q:ColFiber F O g=>x q.1 q.2) ((map_ F O g).apply_symm_apply ⟨v,e⟩)
  right_inv x:=by funext p u j;exact congrArg (fun q:ChildCols F O g=>x q.1 q.2.1 q.2.2) ((map_ F O g).symm_apply_apply ⟨p,u,j⟩)
def extend (v:N.W) (x:Port v→Bool) (e:N.E):Bool:=if h:N.right e=v then x ⟨e,h⟩ else false
omit [CommRing R] in
theorem embedded (x:(v:Old F O g)→Port v.val→Bool) (v:Old F O g) (e:Port v.val):
    colEmbed F O g (coords F O g x) e.val=x v e:=by
  obtain ⟨q,hit⟩:=(col_bijective F O g).surjective ⟨v,e⟩
  have wire:=congrArg (fun u:ColFiber F O g=>u.2.val) hit
  change F.colWire ⟨q.1,O.tiles.colAt q.1 ⟨g,q.2.1,q.2.2⟩⟩=e.val at wire
  rw [←wire,col_physical];exact congrArg (fun u:ColFiber F O g=>x u.1 u.2) hit

def weight (t:Word (a+1)) (c:R) (v:Old F O g) (x:Port v.val→Bool):R:=
  N.rval v.val (extend v.val x)*∏e:Port v.val,
    let q:=(map_ F O g).symm ⟨v,e⟩
    Routing.multiplier O.tiles t q.1 g q.2 c (x e)
theorem local_product (t:Word (a+1)) (c:R) (x:(v:Old F O g)→Port v.val→Bool):
    retainedCol F O g (coords F O g x)*(∏p,∏j:Cols O.tiles p g,Routing.multiplier O.tiles t p g j c ((coords F O g x) p j.1 j.2))=
      ∏v,weight F O g t c v (x v):=by
  classical
  unfold weight;rw [Finset.prod_mul_distrib];apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro v _
    apply N.rlocal;intro e he;rw [extend,dif_pos he];exact embedded F O g x v ⟨e,he⟩
  · let f:=fun q:ChildCols F O g=>Routing.multiplier O.tiles t q.1 g q.2 c ((coords F O g x) q.1 q.2.1 q.2.2)
    change (∏p,∏j:Cols O.tiles p g,f ⟨p,j⟩)=_
    rw [←Fintype.prod_sigma,←(map_ F O g).symm.prod_comp f,Fintype.prod_sigma]
    apply Finset.prod_congr rfl;intro v _;apply Finset.prod_congr rfl;intro e _
    change Routing.multiplier _ _ _ _ _ _ ((fun u:ColFiber F O g=>x u.1 u.2) ((map_ F O g) ((map_ F O g).symm ⟨v,e⟩)))=_
    rw [Equiv.apply_symm_apply]
end Paper7.FourCloneMoment.OldColumns
#print axioms Paper7.FourCloneMoment.OldColumns.local_product
