import Paper7.MarkedEqualityGraph
import Paper7.FinitePrecisionMarkedFrozen

/-! The actual comb owner has degree one in its own marked block; all
other equality copies and the publicly added wire subdivisions have
degree zero. Unused declarations retain their separate two-term factor. -/

namespace Paper7.NativeHardPins.MarkedShadow
open Sparse DefinitionalCNF MarkedFrozen NativeNetwork MvPolynomial NativeBlocks
open scoped BigOperators Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
variable {F : CNF V} (P : Ports F) (M : Finset V)

noncomputable def net : Net (MvPolynomial (Index M) R) :=
  Marked.network P (literal M)

noncomputable def freeFactor : MvPolynomial (Index M) R :=
  Marked.unused P (literal M)

noncomputable def fullPolynomial : MvPolynomial (Index M) R :=
  MainMarks.formal (fun z : {z:V→Bool // Holds F z} => fun i:M => z.val i.val) (fun _=>1)

theorem direct : freeFactor (R:=R) P M*contraction (net (R:=R) P M)=fullPolynomial (R:=R) (F:=F) M := by
  rw [freeFactor,net,Marked.models,fullPolynomial,MainMarks.marker_identity]
  simp only [map_one,one_mul,MarkedFrozen.term]

def oldCharge (m : M) : Vertex P → ℕ :=
  Sum.elim (fun v => if v.2.val=0 then charge M m v.1 else 0) (fun _=>0)

theorem total_charge (m : M) :
    (∑v:Vertex P,oldCharge P M m v)=if P.degree m.val=0 then 0 else 1 := by
  have each (v : V) :
      (∑q:Fin (Comb.nodes (P.degree v)),if q.val=0 then charge M m v else 0)=
        if v=m.val then (if P.degree v=0 then 0 else 1) else 0 := by
    by_cases same : v=m.val
    · simp only [charge,if_pos same]
      exact Comb.root_sum (P.degree v)
    · simp [charge,same]
  simp only [oldCharge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const_zero,add_zero,Fintype.sum_sigma,each]
  simp

theorem local_left (m : M) (v : (net (R:=R) P M).V) (x : (net (R:=R) P M).E→Bool) :
    ((net (R:=R) P M).lval v x).IsWeightedHomogeneous (axis M m) (oldCharge P M m v) := by
  cases v with
  | inl v =>
    rcases v with ⟨v,q⟩
    let spin : Port P (.inl ⟨v,q⟩)→Bool := fun e=>x e.val
    let bit := spin (localPort P v q (.inl (Comb.anchor (P.degree v) q)) (Comb.anchor_at (P.degree v) q))
    change ((if q.val=0 then literal (R:=R) M v bit else 1)*tensor P (.inl ⟨v,q⟩) spin).IsWeightedHomogeneous (axis M m) (if q.val=0 then charge M m v else 0)
    have hmark : (if q.val=0 then literal (R:=R) M v bit else 1).IsWeightedHomogeneous (axis M m) (if q.val=0 then charge M m v else 0) := by
      split
      · exact literal_hom M m v bit
      · exact isWeightedHomogeneous_one R _
    have heq : (tensor P (.inl ⟨v,q⟩) spin : MvPolynomial (Index M) R).IsWeightedHomogeneous (axis M m) 0 := by
      change (if equal P v q spin then (1:MvPolynomial (Index M) R) else 0).IsWeightedHomogeneous (axis M m) 0
      split
      · exact isWeightedHomogeneous_one R _
      · exact isWeightedHomogeneous_zero R _ _
    simpa only [add_zero] using hmark.mul heq
  | inr c =>
    change (CNFPortNetwork.clauseTable (R:=MvPolynomial (Index M) R) F c _).IsWeightedHomogeneous (axis M m) 0
    unfold CNFPortNetwork.clauseTable
    split
    · exact isWeightedHomogeneous_one R _
    · exact isWeightedHomogeneous_zero R _ _

theorem local_right (m : M) (v : (net (R:=R) P M).W) (x : (net (R:=R) P M).E→Bool) :
    ((net (R:=R) P M).rval v x).IsWeightedHomogeneous (axis M m) 0 := by
  change (if x (v,false)=x (v,true) then (1:MvPolynomial (Index M) R) else 0).IsWeightedHomogeneous (axis M m) 0
  split
  · exact isWeightedHomogeneous_one R _
  · exact isWeightedHomogeneous_zero R _ _

theorem unused_homogeneous (m : M) : (freeFactor (R:=R) P M).IsWeightedHomogeneous (axis M m) (if P.degree m.val=0 then 1 else 0) := by
  let mass (v : V) := if P.degree v=0 then charge M m v else 0
  have all_mass : (∑v,mass v)=if P.degree m.val=0 then 1 else 0 := by
    have each (v : V) : mass v=if v=m.val then (if P.degree m.val=0 then 1 else 0) else 0 := by
      by_cases same : v=m.val
      · subst v;simp [mass,charge]
      · simp [mass,charge,same]
    simp only [each]
    simp
  have local_ (v : V) :
      (if P.degree v=0 then literal (R:=R) M v false+literal M v true else 1).IsWeightedHomogeneous (axis M m) (mass v) := by
    by_cases zero : P.degree v=0
    · simpa only [mass,if_pos zero] using (literal_hom (R:=R) M m v false).add (literal_hom M m v true)
    · simpa only [mass,if_neg zero] using isWeightedHomogeneous_one R (axis M m)
  rw [←all_mass]
  exact IsWeightedHomogeneous.prod Finset.univ _ mass (fun v _=>local_ v)

end Paper7.NativeHardPins.MarkedShadow
#print axioms Paper7.NativeHardPins.MarkedShadow.direct
#print axioms Paper7.NativeHardPins.MarkedShadow.total_charge
#print axioms Paper7.NativeHardPins.MarkedShadow.local_left
#print axioms Paper7.NativeHardPins.MarkedShadow.unused_homogeneous
