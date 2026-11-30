import Paper7.AlgebraPermissionExposedFirstFitSeats
import Paper7.AlgebraPermissionExposedAllocationBudget
import Paper7.AlgebraPermissionExposedGeometry
import Paper7.AlgebraPermissionDiagonalOrder

/-! The original measured bounded-degree ordinary CNF receives
the published nonreflected layout from its actual clause-file order
and its supplied numbering of declared variables. -/
namespace Paper7.PermissionExposedGreedyGeometry
open DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats PermissionExposedGeometry PermissionExposedFirstFit
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (G:CNF V) (ids:V≃Fin (Fintype.card V))
local notation "N" => PermissionDiagonalOrder.total G

def nodeId:Nodes G≃Fin (s G):=(ids.sumCongr (Equiv.refl _)).trans finSumFinEquiv
def wireId:Position G×Bool≃Fin N×Bool:=(PermissionDiagonalOrder.numbering G).prodCongr (Equiv.refl Bool)
def sourceOwner (x:Fin N×Bool):Fin (s G):=nodeId G ids (sideOwner G ((wireId G).symm x))

theorem degree (small:∀v,Fintype.card (Fiber G v)≤3) (three:∀D∈G,D.length≤3)
    (v:Fin (s G)):Fintype.card {x:Fin N×Bool // sourceOwner G ids x=v}≤3:=by
  let z:Nodes G:=(nodeId G ids).symm v
  let e: {p:Position G×Bool // sideOwner G p=z}≃{x:Fin N×Bool // sourceOwner G ids x=v}:=
    (wireId G).subtypeEquiv (p:=fun p=>sideOwner G p=z) (q:=fun x=>sourceOwner G ids x=v) (by
      intro p;unfold sourceOwner;simp only [Equiv.symm_apply_apply]
      exact (nodeId G ids).eq_symm_apply)
  rw [←Fintype.card_congr e]
  cases z with
  | inl u=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide G u)];exact small u
  | inr j=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.clauseSide G j),Fintype.card_fin];exact three _ (List.getElem_mem ..)

def room_:
    3*(s G/labels (k G)+1)+3*(s G/labels (k G)+1)<(reserveCount (k G) (b G)-1)*labels (k G):=by
  have h:=PermissionExposedAllocationBudget.slack (s G) (m G)
  change 6*(s G/labels (k G)+1)<(reserveCount (k G) (b G)-1)*labels (k G) at h
  omega

def geometry (small:∀v,Fintype.card (Fiber G v)≤3) (three:∀D∈G,D.length≤3):Geometry G:=by
  let o:=sourceOwner G ids
  let R:=reserveCount (k G) (b G)
  let es:=ends (q:=labels (k G)) o
  let order:=PermissionDiagonalOrder.numbering G
  let a:=assignment (k G) (b G) 3 o (degree G ids small three) (room_ G)
  let l:=fun v:Nodes G=>label (k G) (bucket (nodeId G ids v))
  let c:=fun p:Position G=>label (k G) (color R es (order p).val)
  let slots:Position G×Bool↪Segment (k G) 64 (b G):=(wireId G).toEmbedding.trans a
  have loc (x:Position G×Bool):cell (seat (slots x) 0)=(l (sideOwner G x),c x.1):=by
    have h:=assigned (k G) (b G) 3 o (degree G ids small three) (room_ G) (wireId G x)
    simpa only [o,sourceOwner,Equiv.symm_apply_apply] using h
  refine ⟨l,c,slots,fun _=>rfl,?_,loc⟩
  intro x;rw [loc];exact fixed_core 0 0 _ _

#print axioms degree
#print axioms geometry
end Paper7.PermissionExposedGreedyGeometry
