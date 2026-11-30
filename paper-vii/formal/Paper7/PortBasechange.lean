import Paper7.CircuitBasechange
import Paper7.GridCNFCircuit

namespace Paper7.PortBasechange

open TreeDescent FiniteArithmetic PortPolynomial
open scoped BigOperators Classical

variable {R S V E : Type} [CommRing R] [CommRing S] [Fintype V] [Fintype E]

theorem sign (f : R →+* S) (x : E → Bool) : f (BooleanTop.sign x)=BooleanTop.sign x := by
  simp only [BooleanTop.sign,map_prod,apply_ite,map_one,map_neg]

omit [Fintype V] in
theorem clause (f : R →+* S) (F : DefinitionalCNF.CNF V) (c : Fin F.length)
    (x : Port (CNFPortNetwork.clauseEnd F) c → Bool) :
    f (CNFPortNetwork.clauseTable F c x)=CNFPortNetwork.clauseTable F c x := by
  unfold CNFPortNetwork.clauseTable
  split_ifs <;> simp

theorem boolean_expr (f : R →+* S) (F : DefinitionalCNF.CNF V) :
    exprMap f (BooleanPortCircuit.expr F)=BooleanPortCircuit.expr F := by
  simp only [BooleanPortCircuit.expr,exprMap,PortTableCircuit.sideExpr,finiteProd_map,
    PortTableCircuit.localExpr,finiteSum_map,BooleanPortCircuit.sourceEntry,
    BooleanPortCircuit.clauseEntry,BooleanPortCircuit.marker,apply_ite,wireMap,
    Sum.map_inr,Sum.map_inl,Function.id_def,map_one,map_neg,map_zero,sign,clause]

theorem grid_expr (f : R →+* S) (F : DefinitionalCNF.CNF V) (c : R) :
    exprMap f (GridCNFCircuit.expr F c)=GridCNFCircuit.expr F (f c) := by
  simp only [GridCNFCircuit.expr,exprMap,PortTableCircuit.sideExpr,finiteProd_map,
    PortTableCircuit.localExpr,finiteSum_map,GridCNFCircuit.sourceEntry,
    GridCNFCircuit.clauseEntry,GridCNFCircuit.left,GridCNFCircuit.right,apply_ite,wireMap,
    Sum.map_inr,Sum.map_inl,Function.id_def,map_one,map_zero,clause]

#print axioms sign
#print axioms clause
#print axioms boolean_expr
#print axioms grid_expr

end Paper7.PortBasechange
