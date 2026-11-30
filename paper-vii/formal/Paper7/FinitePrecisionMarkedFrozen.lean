import Paper7.AlgebraSourceCNFGraph
import Paper7.AlgebraFrozenCoordinates
import Paper7.AlgebraFrozenBlocks
import Paper7.MainMarkerGeometry

/-! Literal weights on the actual once-subdivided CNF graph, including
unused declared variables. The same graph is the input of the full
canonical-packet Appendix D rational recursion. -/

namespace Paper7.MarkedFrozen
open NativeNetwork NativeOrder NativeShadow NativeBlocks SourceHost SourceFormula DefinitionalCNF
  CNFCloning PortPolynomial MvPolynomial TruncatedProbeMenu NativeCauchy
open scoped BigOperators Polynomial Classical
variable {V R:Type} [Fintype V] [DecidableEq V] [CommRing R] (F:CNF V) (M:Finset V)
abbrev Index:Type:=M×Bool

noncomputable def literal (v:V) (b:Bool) : MvPolynomial (Index M) R :=
  if h:v∈M then X (⟨v,h⟩,b) else 1

def axis (m:M) (i:Index M) : ℕ:=if i.1=m then 1 else 0
def charge (m:M) (v:V) : ℕ:=if v=m.val then 1 else 0

omit [Fintype V] in
theorem literal_hom (m:M) (v:V) (b:Bool) : (literal (R:=R) M v b).IsWeightedHomogeneous
    (axis M m) (charge M m v) := by
  unfold literal charge
  split
  · rename_i h
    have eq:axis M m (⟨v,h⟩,b)=(if v=m.val then 1 else 0):=by
      simp only [axis,Subtype.ext_iff]
    rw [←eq]
    exact isWeightedHomogeneous_X R _ _
  · rename_i h
    have ne:v≠m.val:=fun e=>h (e ▸ m.property)
    rw [if_neg ne]
    exact isWeightedHomogeneous_one R _

theorem term (z:V→Bool) : (∏v,literal (R:=R) M v (z v))=∏i:M,X (i,z i.val) := by
  classical
  calc
    (∏v,literal (R:=R) M v (z v)) = ∏v∈M,literal (R:=R) M v (z v) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ M)
      intro v _ hv
      exact dif_neg hv
    _ = ∏i:M,literal (R:=R) M i.val (z i.val) := by
      symm
      exact Finset.prod_coe_sort M (fun v:V=>literal (R:=R) M v (z v))
    _ = ∏i:M,X (i,z i.val) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [literal,dif_pos i.property]

noncomputable def net : Net (MvPolynomial (Index M) R):=
  subdivide (sideOwner F) (physicalTable F (literal M))

theorem direct : NativeNetwork.contraction (net (R:=R) F M)=
    MainMarks.formal (fun z:{z:V→Bool // Holds F z}=>fun i:M=>z.val i.val) (fun _=>(1:R)) := by
  rw [net,subdivision,tensor_value,CNFPortNetwork.models_sum,MainMarks.marker_identity]
  simp only [map_one,one_mul,term]

theorem local_left (m:M) (v:(net (R:=R) F M).V) (x:(net (R:=R) F M).E→Bool) :
    ((net (R:=R) F M).lval v x).IsWeightedHomogeneous (axis M m)
      (Sum.elim (charge M m) (fun _=>0) v) := by
  cases v with
  | inl v=>
    change (WireCopies.table (owner F) (literal M) v _).IsWeightedHomogeneous _ _
    unfold WireCopies.table
    apply IsWeightedHomogeneous.sum
    intro b _;split
    · exact literal_hom M m v b
    · exact isWeightedHomogeneous_zero R _ _
  | inr c=>
    change (CNFPortNetwork.clauseTable (R:=MvPolynomial (Index M) R) F c _).IsWeightedHomogeneous (axis M m) 0
    unfold CNFPortNetwork.clauseTable
    split
    · exact isWeightedHomogeneous_one R _
    · exact isWeightedHomogeneous_zero R _ _

theorem local_right (m:M) (v:(net (R:=R) F M).W) (x:(net (R:=R) F M).E→Bool) :
    ((net (R:=R) F M).rval v x).IsWeightedHomogeneous (axis M m) 0 := by
  change IsWeightedHomogeneous (axis M m)
    (if x (v,false)=x (v,true) then (1:MvPolynomial (Index M) R) else 0) 0
  split
  · exact isWeightedHomogeneous_one R _
  · exact isWeightedHomogeneous_zero R _ _

variable {f:Polynomial Base} (hf:f.Monic) (hd:0<f.natDegree) {ell H p:ℕ}
  (T:Run (source hf hd ell (Index M)) H p (net (R:=Coeff f ell) F M))

theorem multihomogeneous (m:M) : T.execute.IsWeightedHomogeneous (axis M m) 1 := by
  let l : (net (R:=Coeff f ell) F M).V→ℕ:=Sum.elim (charge M m) (fun _=>0)
  have lc:(∑v,l v)=1:=by
    change (∑v:Nodes F,Sum.elim (charge M m) (fun _=>0) v)=1
    simp [Fintype.sum_sum_type,charge]
  have h:=run_blocks (twoBasis hf hd ell) (toRational f ell) (axis M m)
    T l (fun _=>0) (local_left F M m) (local_right F M m)
  simpa only [lc,Finset.sum_const_zero,add_zero] using h

theorem error : ∃E:MvPolynomial (Index M) (Coeff f ell),∀(s:Index M→₀ℕ)(u v:ℕ),
    uv (hf.map rationalMap) ell u v (coeff s T.execute)=
      rationalMap (uv hf ell u v (coeff s
        (MainMarks.formal (fun z:{z:V→Bool//Holds F z}=>fun i:M=>z.val i.val) (fun _=>(1:Coeff f ell)))))+
      (2:ℚ)^(p+1)*rationalMap (uv hf ell u v (coeff s E)) := by
  rw [←direct];exact all_coordinates hf hd T

#print axioms direct
#print axioms multihomogeneous
#print axioms error
end Paper7.MarkedFrozen
