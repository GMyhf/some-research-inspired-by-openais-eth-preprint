import Paper7.AlgebraPermissionDNNFProgram
import Paper7.AlgebraPermissionDecisionMonomials
import Paper7.AlgebraPermissionGateConsequences
import Paper7.AlgebraPermissionMonotoneProgram
import Paper7.MainLiteralMarks

/-! Hard singletons and ordinary availability decisions, both from the
same printed physical family, force an exponential-size DNNF even with
existential auxiliaries and nondeterministic OR gates. -/
namespace Paper7.PermissionDNNFLower
open Finset DNNF TreeDescent MvPolynomial OrdinaryPermissions CopyCuts PermissionCycleMonomials
open PermissionWeightedScope PermissionScopeSmoothing PermissionDecisionMonomials PermissionDNNFProgram
open PermissionExpressionProgram HomogeneousCompilation
open scoped Classical BigOperators
noncomputable section
variable {V W:Type}[Fintype V][DecidableEq V][DecidableEq W]{g:ℕ}
def markers (v:V)(b:Bool):Option (V×Bool):=some (v,b)
theorem independent (D:DAG (V⊕W) g)(hd:D.Decomp)(x:V→Bool):
    let r:=complete markers D.project
    r.len≤8*(Fintype.card V+1)*(g+1) ∧
    (MainMarks.exponent x∈(vals r.body r.root).support ↔ ∃y:W→Bool,D.sem (Sum.elim x y) D.root):=by
  have p:=synthesis markers D.project
  refine ⟨p.2.1,?_⟩
  dsimp only
  rw [p.2.2,existential markers D hd]
  have eq(t:V→Bool):label markers univ t=MainMarks.exponent t:=rfl
  simp only [eq,MainMarks.exponent_injective.eq_iff]
  constructor
  · rintro ⟨a,ok,rfl⟩;exact ok
  · intro ok;exact ⟨x,ok,rfl⟩

variable {N K:ℕ}(large:4≤N)(root:Fin N)(copy:Fin K)(D:DAG (Edge N⊕W) g)(hd:D.Decomp)
def raw:=complete mark D.project
def poly_:=vals (raw D).body (raw D).root
def hardCorrect:Prop:=∀x:Edge N→Bool,(∃y:W→Bool,D.sem (Sum.elim x y) D.root) ↔
    0<Fintype.card (model (PhysicalCells.F root (hardSign copy x)))
def softCorrect:Prop:=∀x:Edge N→Bool,(∃y:W→Bool,D.sem (Sum.elim x y) D.root) ↔
    0<Fintype.card (model (PhysicalCells.F root (softSign copy x)))

include hd in
theorem hard_support_ (big:2≤N)(correct:hardCorrect root copy D):(poly_ D).support=family big:=by
  ext m
  have p:=synthesis (mark (I:=Edge N)) D.project
  change m∈(vals (complete mark D.project).body (complete mark D.project).root).support ↔ _
  rw [p.2.2,existential mark D hd,←hard_support big m]
  exact exists_congr (fun x=>and_congr_left (fun _=>(correct x).trans (hard big root copy x)))

include hd in
theorem soft_support_ (big:2≤N)(correct:softCorrect root copy D):(homogeneousComponent N (poly_ D)).support=family big:=by
  ext m
  have p:=synthesis (mark (I:=Edge N)) D.project
  have supp:m∈(poly_ D).support ↔ ∃x,accepts big x ∧ label mark univ x=m:=by
    change m∈(vals (complete mark D.project).body (complete mark D.project).root).support ↔ _
    rw [p.2.2,existential mark D hd]
    exact exists_congr (fun x=>and_congr_left (fun _=>(correct x).trans (soft big root copy x)))
  rw [mem_support_iff,coeff_homogeneousComponent]
  by_cases deg:m.degree=N
  · rw [if_pos deg,←mem_support_iff,supp,←hard_support big m]
    exact exists_congr (fun x=>and_congr_left (fun eq=>degree_slice big x (eq ▸ deg)))
  · rw [if_neg deg]
    exact iff_of_false (fun h=>h rfl) (fun good=>deg (sameDegree big good))

include hd large in
theorem hard_price (correct:hardCorrect root copy D):
    2^(N/3-1)≤8*(N*(N-1)+1)*(g+1):=by
  let r:=raw D
  have p:=synthesis (mark (I:=Edge N)) D.project
  have actual:=PermissionMonotoneProgram.synthesis r.body r.root p.1
  have lower:=PermissionGateConsequences.support_price large _ actual.1
    ((congrArg MvPolynomial.support actual.2.2).trans (hard_support_ root copy D hd (by omega) correct))
  exact lower.trans (actual.2.1.trans (by simpa only [edge_card] using p.2.1))

include hd large in
theorem decision_price (correct:softCorrect root copy D):
    2^(N/3-1)≤16*(N*(N-1)+1)*(g+1)*(N+1)^2:=by
  let r:=raw D
  have p:=synthesis (mark (I:=Edge N)) D.project
  have lower:=PermissionGateConsequences.support_price large (extract N r.body r.root)
    (PermissionPositiveCircuit.extraction _ _ p.1 _)
    ((congrArg MvPolynomial.support (extract_polynomial N r.body r.root)).trans (soft_support_ root copy D hd (by omega) correct))
  have size:r.len≤8*(N*(N-1)+1)*(g+1):=by simpa only [edge_card] using p.2.1
  exact lower.trans ((extract_cost ..).trans (Nat.mul_le_mul_right _ (by nlinarith only [size])))

#print axioms independent
#print axioms hard_price
#print axioms decision_price
end
end Paper7.PermissionDNNFLower
