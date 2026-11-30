import Paper7.GlobalLayoutCNFGraph
import Paper7.AlgebraPermissionUniversalAugmentedDegree
import Paper7.NativeDfsOriginArity
import Mathlib.Data.List.ProdSigma

/-! The physical ordered edge records biject with the two half-edges of
each real literal. This identification preserves both original incident
vertices, including repeated literals in one clause and unused variables. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFGraph
open CNFPorts CNFCloning SourceFormula PermissionDiagonalOrder NativeDfsNetwork NativeDfsNetwork.PortWords
open scoped Classical

def positions (p:Form):List (Position p.val.F):=(List.finRange p.val.m).sigma (fun c=>List.finRange (p.val.F[c].length))
theorem expanded (p:Form):occurrences p=(positions p).product [false,true]:=by
  simp only [occurrences,positions,List.product,List.sigma,List.flatMap_assoc,List.flatMap_map,List.map_cons,List.map_nil];rfl

theorem all_edge (p:Form) (e:E p):e∈occurrences p:=by
  rw [expanded];apply List.mem_product.mpr;constructor
  · exact List.mem_sigma.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  · cases e.2 <;>simp

theorem distinct (p:Form):(occurrences p).Nodup:=by
  rw [expanded];apply List.Nodup.product _ (by decide:([false,true]:List Bool).Nodup)
  exact (List.nodup_finRange _).sigma (fun c=>List.nodup_finRange _)

def named (p:Form):Fin (all_ p)≃E p:=Equiv.ofBijective (edge p) ⟨List.nodup_iff_injective_get.mp (distinct p),
  fun e=>List.mem_iff_get.mp (all_edge p e)⟩
theorem population (p:Form):all_ p=total p.val.F*2:=by
  have eq:=Fintype.card_congr (named p);simpa only [E,Fintype.card_fin,Fintype.card_prod,measured,Fintype.card_bool] using eq

theorem left_name (p:Form) (s d w:ℕ) (desc e):(graph p s d w desc).x e=rowId p (sideOwner p.val.F (named p e)):=rfl
theorem right_name (p:Form) (s d w:ℕ) (desc e):(graph p s d w desc).y e=numbering p.val.F (named p e).1:=rfl

def leftFiber (p:Form) (v:Nodes p.val.F):{i:Fin (all_ p)//vertex p (edge p i)=rowId p v}≃{e:E p//sideOwner p.val.F e=v}:=
  (named p).subtypeEquiv (fun _=>finSumFinEquiv.injective.eq_iff)
def rightFiber (p:Form) (c:Position p.val.F):{i:Fin (all_ p)//column p (edge p i)=numbering p.val.F c}≃Bool:=
  ((named p).subtypeEquiv (p:=fun i=>column p (edge p i)=numbering p.val.F c) (q:=fun e=>e.1=c)
    (fun _=>(numbering p.val.F).injective.eq_iff)).trans
    {toFun:=fun e=>e.val.2,invFun:=fun b=>⟨(c,b),rfl⟩,left_inv:=fun e=>Subtype.ext (Prod.ext e.property.symm rfl),right_inv:=fun _=>rfl}

theorem left_degree (p:Form) (bound:∀x,Fintype.card (Fiber p.val.F x)≤3) (v:Nm p):
    Fintype.card {i:Fin (all_ p)//vertex p (edge p i)=v}≤3:=by
  let u:Nodes p.val.F:=finSumFinEquiv.symm v
  have eq:rowId p u=v:=finSumFinEquiv.apply_symm_apply _
  rw [←eq,Fintype.card_congr (leftFiber p u)]
  cases u with
  | inl x=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide p.val.F x)];exact bound x
  | inr c=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.clauseSide p.val.F c),Fintype.card_fin];exact p.val.three _ (List.getElem_mem ..)

theorem right_degree (p:Form) (v:Col p):Fintype.card {i:Fin (all_ p)//column p (edge p i)=v}=2:=by
  let c:Position p.val.F:=(numbering p.val.F).symm v
  have eq:numbering p.val.F c=v:=(numbering p.val.F).apply_symm_apply _
  rw [←eq,Fintype.card_congr (rightFiber p c),Fintype.card_bool]
end Paper7.GlobalLayout.CNFGraph
#print axioms Paper7.GlobalLayout.CNFGraph.named
#print axioms Paper7.GlobalLayout.CNFGraph.left_degree
#print axioms Paper7.GlobalLayout.CNFGraph.right_degree
