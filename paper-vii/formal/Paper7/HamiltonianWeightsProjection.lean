import Paper7.HamiltonianWeightsPorts

/-! Literal-preserving projection of an arbitrary weighted CNF to the
standard complete directed Hamiltonian polynomial (in every characteristic). -/
noncomputable section
namespace Paper7.HamiltonianWeights
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource DefinitionalCNF
open TreeDescent Equiv MvPolynomial HamiltonianUniversal
open scoped BigOperators Classical
set_option maxHeartbeats 650000
variable {V W K I:Type} [Fintype V] [Fintype W] [Field K]

abbrev Cycles (V:Type) [Fintype V]:={f:Perm V//f.IsCycleOn Set.univ}
noncomputable local instance cyclesType (V:Type) [Fintype V]:Fintype (Cycles V):=Fintype.ofFinite _
noncomputable def cycleSum {R:Type*} [CommSemiring R] (w:V→V→R):R:=
  ∑f:Cycles V,∏i,w i (f.val i)

def cycles_iso (e:V≃W):Cycles V≃Cycles W:=Equiv.subtypeEquiv e.permCongr fun f=>by
  constructor
  · exact GlobalParitySortedCycle.relabel e f
  · intro h;have back:=GlobalParitySortedCycle.relabel e.symm (e.permCongr f) h
    simpa only [←Equiv.permCongr_symm,Equiv.symm_apply_apply] using back

theorem transport {R:Type*} [CommSemiring R] (e:V≃W) (w:V→V→R):
    cycleSum (fun i j=>w (e.symm i) (e.symm j))=cycleSum w:=by
  symm;apply Fintype.sum_equiv (cycles_iso e)
  intro f;change (∏i,w i (f.val i))=∏j,w (e.symm j) (e.symm ((e.permCongr f.val) j))
  rw [←Equiv.prod_comp e (fun j=>w (e.symm j) (e.symm ((e.permCongr f.val) j)))]
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]

def full_iso (n:ℕ):HamiltonianPolynomial.Supported (graph n)≃Cycles (Fin (n+1)) where
  toFun f:=⟨f.val.val,f.property⟩
  invFun f:=⟨⟨f.val,fun _=>rfl⟩,f.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem full {R:Type*} [CommSemiring R] (n:ℕ) (w:Fin (n+1)→Fin (n+1)→R):
    HamiltonianPolynomial.polynomial (graph n) (fun ij=>w ij.1 ij.2)=cycleSum w:=
by
  unfold HamiltonianPolynomial.polynomial cycleSum
  letI:Fintype (HamiltonianPolynomial.Supported (graph n)):=HamiltonianPolynomial.supportedFintype _
  let f: HamiltonianPolynomial.Supported (graph n) → R := fun z => ∏i,w i (z.val.val i)
  let g: Cycles (Fin (n+1)) → R := fun z => ∏i,w i (z.val i)
  have eq:∀z,f z=g (full_iso n z):=fun z=>rfl
  have result:=Fintype.sum_equiv (full_iso n) f g eq
  exact result

variable {n m h:ℕ}
def hasArcs (T:Table n m h) (f:Cycles (Vertex n m h)):=∀i,T.arc i (f.val i)
def within (T:Table n m h):{f:Cycles (Vertex n m h)//hasArcs T f}≃T.Tours where
  toFun f:=⟨f.val.val,f.val.property,f.property⟩
  invFun f:=⟨⟨f.val,f.property.1⟩,f.property.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem guarded {R:Type*} [CommSemiring R] (T:Table n m h) (w:Vertex n m h→Vertex n m h→R):
    cycleSum (fun i j=>if T.arc i j then w i j else 0)=∑f:T.Tours,∏i,w i (f.val i):=by
  classical
  have each (f:Cycles (Vertex n m h)):(∏i,if T.arc i (f.val i) then w i (f.val i) else 0)=
      if hasArcs T f then ∏i,w i (f.val i) else 0:=by
    by_cases ok:hasArcs T f
    · simp [ok,show ∀i,T.arc i (f.val i) from ok]
    · rw [if_neg ok];change ¬∀i,T.arc i (f.val i) at ok;push_neg at ok
      obtain ⟨i,bad⟩:=ok;exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg bad)
  unfold cycleSum;simp_rw [each];rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=hasArcs T) (by simp)]
  exact Fintype.sum_equiv (within T) _ _ fun _=>rfl

def vertexIndex (F:CNF (Fin n)):=Table.predSize n (padded F).length (PermissionDiagonalOrder.total (padded F))
def names (F:CNF (Fin n)):
    Vertex n (padded F).length (PermissionDiagonalOrder.total (padded F))≃Fin (vertexIndex F+1):=
  Fintype.equivFinOfCardEq Table.num

def wires (F:CNF (Fin n)) (w:Fin n→Bool→Wire K I):
    Fin (vertexIndex F+1)×Fin (vertexIndex F+1)→Wire K I:=fun ij=>
  let T:=table (padded F);let i:=(names F).symm ij.1;let j:=(names F).symm ij.2
  if T.arc i j then label T (.inr 1) w i j else .inr 0

theorem value (F:CNF (Fin n)) (w:Fin n→Bool→Wire K I):
    ArithmeticProjection.project (wires F w) ((HC K).polynomial (vertexIndex F))=
    ∑x:{x//Holds F x},∏v,Wire.evalMap C X (w v (x.val v)):=by
  let T:=table (padded F)
  let g:=fun i j=>if T.arc i j then label T (1:MvPolynomial I K) (fun v b=>Wire.evalMap C X (w v b)) i j else 0
  have read_ (i j:Fin (vertexIndex F+1)):Wire.evalMap C X (wires F w (i,j))=g ((names F).symm i) ((names F).symm j):=by
    dsimp only [wires,g,T];split <;> rename_i hh
    · cases o:owner ((names F).symm i) <;>simp [label,o,Wire.evalMap]
    · simp [Wire.evalMap]
  change ArithmeticProjection.project _ (HamiltonianPolynomial.polynomial (graph _) X)=_
  simp only [HamiltonianPolynomial.polynomial,map_sum,map_prod,ArithmeticProjection.project_X,read_]
  change HamiltonianPolynomial.polynomial (graph _) (fun ij=>g ((names F).symm ij.1) ((names F).symm ij.2))=_
  rw [full (vertexIndex F) (fun i j=>g ((names F).symm i) ((names F).symm j)),transport (names F) g,show g=(fun i j=>if T.arc i j then label T 1 (fun v b=>Wire.evalMap C X (w v b)) i j else 0) from rfl,guarded]
  exact weighted_tours F _

end Paper7.HamiltonianWeights
#print axioms Paper7.HamiltonianWeights.guarded
#print axioms Paper7.HamiltonianWeights.value
