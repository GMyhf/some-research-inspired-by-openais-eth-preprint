import Paper7.CircuitBlocksD2RootCoordinates
import Paper7.CircuitBlocksLocalGraphRoot

namespace Paper7.CircuitBlocks.Boundary.Monomial
open MainReconstruction NativeNetwork Source SharedCircuit TruthCNF NativeIntegerMonomial NativeFinite Polynomial PermissionCompanionPolynomial
open scoped Polynomial BigOperators

def converted {A:Type} (N:Net ℤ) (u:ℤ→A):Net A where
  E:=N.E
  V:=N.V
  W:=N.W
  eFinite:=N.eFinite
  vFinite:=N.vFinite
  wFinite:=N.wFinite
  left:=N.left
  right:=N.right
  lval v x:=u (N.lval v x)
  rval v x:=u (N.rval v x)
  llocal j x y same:=congrArg u (N.llocal j x y same)
  rlocal j x y same:=congrArg u (N.rlocal j x y same)

def pointValue (N:Net ℤ) (x:N.E→Bool):N.V⊕N.W→ℤ:=Sum.elim (fun j=>N.lval j x) (fun j=>N.rval j x)
def numbering (N:Net ℤ) (lr:N.V≃Fin l) (rr:N.W≃Fin r):N.V⊕N.W≃Fin (l+r):=(Equiv.sumCongr lr rr).trans finSumFinEquiv
def weights (N:Net ℤ) (edges:N.E≃Fin M) (lr:N.V≃Fin l) (rr:N.W≃Fin r) (j:Fin (l+r)) (X:Fin M→Bool):ℤ:=
  pointValue N (X∘edges) ((numbering N lr rr).symm j)

theorem source_sum {A:Type} [CommRing A] (N:Net ℤ) (edges:N.E≃Fin M) (lr:N.V≃Fin l) (rr:N.W≃Fin r) (u:ℤ→A):
    NativeNetwork.contraction (converted N u)=∑x,∏j,u (weights N edges lr rr j x):=by
  classical
  let choices:(Fin M→Bool)≃(N.E→Bool):=Equiv.arrowCongr edges.symm (.refl Bool)
  let ord:=numbering N lr rr
  let factor:=fun x:N.E→Bool=>(∏j,u (N.lval j x))*∏j,u (N.rval j x)
  have choices_val (x:Fin M→Bool):choices x=x∘edges:=rfl
  change (∑x,factor x)=_
  rw [←choices.sum_comp factor]
  apply Finset.sum_congr rfl;intro X _
  rw [choices_val]
  have prod:=ord.prod_comp (fun j=>u (weights N edges lr rr j X))
  rw [←prod,Fintype.prod_sum_type]
  change factor (X∘edges)=_
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro i _
    simp only [weights,ord,Equiv.symm_apply_apply];rfl
  · apply Finset.prod_congr rfl;intro i _
    simp only [weights,ord,Equiv.symm_apply_apply];rfl

theorem encoded_graph (N:Net ℤ) (edges:N.E≃Fin M) (lr:N.V≃Fin l) (rr:N.W≃Fin r)
    (f:TruncatedProbeMenu.Base[X]) (p q:ℕ) (prime:q.Prime) (j:Fin (1+(l+r)*(q-2))):
    readJet _ j (NativeNetwork.contraction (converted N (localJet f p (1+(l+r)*(q-2)) q)))=
      (coefficients q prime (weights N edges lr rr) j:NativeWords.Word (AdjoinRoot f) p):=by
  rw [source_sum N edges lr rr];exact root_coefficient f p q prime _ j

theorem integer_graph (N:Net ℤ) (edges:N.E≃Fin M) (lr:N.V≃Fin l) (rr:N.W≃Fin r):
    NativeIntegerMonomial.contraction (weights N edges lr rr)=NativeNetwork.contraction N:=by
  have bridge:=source_sum N edges lr rr id
  exact bridge.symm

theorem circuit_contraction (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g):
    NativeIntegerMonomial.contraction (weights (graph O p o) (edgeId O p) (vertexId O p) (wireId O p))=
      (Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}:ℤ):=
  (integer_graph ..).trans (Boundary.count O p o)

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.encoded_graph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.circuit_contraction

