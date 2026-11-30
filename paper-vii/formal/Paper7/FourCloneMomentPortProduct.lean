import Paper7.FourCloneMomentFirstPorts
import Paper7.FourCloneMomentSubdivision
import Paper7.FourCloneMomentColumnPorts

/-! Every original degree-two row at the chosen node is explicitly
summed and its unary transported to the actual column port in its
packet. The structural assumption is only the disjointness of first
seats in the underlying ordered incidence graph. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativePackets NativeTiles NativeNetwork SelectedRows ModeLabels ZeroMode PersistedPorts PermissionUniversalVertex
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r)
theorem transported (separate:Routing.separate F) (g:Fin r) (x:ColBits O.tiles g):
    Mode.rowProduct F O g x=∏p,∏j:Cols O.tiles p g,Routing.multiplier O.tiles (Kernel.last a) p g j (Kernel.binomial a:R) (x p j.1 j.2):=by
  classical
  let t:=Kernel.last a
  let c:R:=(Kernel.binomial a:R)
  let read:=rowEmbed F O g (route O.tiles t g x)
  have vert (v:Vert F O g):table (N:=network G regular R σ) v.val c (fun e=>read e.val)=
      ∏e:Edge (N:=network G regular R σ) v.val,Routing.unary c (read e.val):=by
    apply rowTable G regular σ v.val c
    by_cases first:Routing.first F (v.val,false)
    · right;apply Routing.missing F O (e:=(v.val,true)) (g:=g) (belongs:=v.property)
      intro two
      have impossible_:=separate _ _ first two rfl
      exact Bool.false_ne_true (congrArg Prod.snd impossible_)
    · left;exact Routing.missing F O first g v.property x
  unfold Mode.rowProduct
  change (∏v:Vert F O g,table v.val c (fun e=>read e.val))=_
  simp_rw [vert]
  let k:=fun u:RowFiber F O g=>Routing.unary c (read u.2.val)
  change (∏v:Vert F O g,∏e:Edge v.val,k ⟨v,e⟩)=_
  rw [←Fintype.prod_sigma,←(Equiv.ofBijective _ (row_bijective F O g)).prod_comp k,Fintype.prod_sigma]
  apply Finset.prod_congr rfl;intro p _
  have at_ (i:Fin (O.tiles.rows p g)):k (rowFiber F O g ⟨p,i⟩)=Routing.unary c (route O.tiles t g x p i):=by
    unfold k read;change Routing.unary c (rowEmbed F O g (route O.tiles t g x) (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩))=_
    rw [row_physical]
  exact (Finset.prod_congr rfl (fun i _=>at_ i)).trans (Routing.switched O.tiles t p g c (fun j=>x p j.1 j.2))
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.transported
