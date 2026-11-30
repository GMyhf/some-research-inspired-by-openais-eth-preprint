import Paper7.AlgebraPermissionWeightedScope

/-! Smoothing omitted marked variables at each OR edge and at the
root. Decomposability suffices for every positive support assertion. -/
namespace Paper7.PermissionScopeSmoothing
open Finset MvPolynomial DNNF PermissionWeightedScope
open scoped Classical BigOperators
noncomputable section
variable {V J:Type}[DecidableEq V](w:V→Bool→Option J)
def free (S:Finset V):QPoly J:=∏v∈S,(atom w v false+atom w v true)
def pad (p:QPoly J)(S T:Finset V):QPoly J:=p*free w (T\S)

omit [DecidableEq V] in
theorem both (v:V):Rep w (atom w v false+atom w v true) {v} (fun _=>True):=by
  apply pred w (PermissionWeightedScope.add w (literal w v false) (literal w v true))
  intro x;cases x v <;> simp
theorem free_ok (S:Finset V):Rep w (free w S) S (fun _=>True):=by
  induction S using Finset.induction_on with
  | empty=>simpa only [free,prod_empty,if_true] using const w true
  | @insert v S out ih=>
    have dis:Disjoint {v} S:=disjoint_singleton_left.mpr out
    have join:=mul w (both w v) ih dis
    rw [singleton_union] at join
    rw [free,prod_insert out]
    exact pred w join (fun _=>by simp)
theorem pad_ok {A:QPoly J}{S T:Finset V}{F:(V→Bool)→Prop}(ok:Rep w A S F)(sub:S⊆T):Rep w (pad w A S T) T F:=by
  have join:=mul w ok (free_ok w (T\S)) disjoint_sdiff
  rw [union_sdiff_of_subset sub] at join
  exact pred w join (fun _=>by simp)

variable {g:ℕ}(D:DAG V g)
def compute (i:Fin g):QPoly J:=
  match D.node i with
  | .lit v b=>atom w v b
  | .const b=>if b then 1 else 0
  | .branch true c=>compute (down i (c false))*compute (down i (c true))
  | .branch false c=>pad w (compute (down i (c false))) (D.scope (down i (c false))) (D.scope i)+
      pad w (compute (down i (c true))) (D.scope (down i (c true))) (D.scope i)
termination_by i.val
decreasing_by all_goals exact (c _).isLt

theorem node (hd:D.Decomp)(i:Fin g):Rep w (compute w D i) (D.scope i) (fun x=>D.sem x i):=by
  rw [compute.eq_1]
  cases h:D.node i with
  | lit v b=>
    have scope:D.scope i={v}:=by rw [DAG.scope.eq_1 D i,h];rfl
    rw [scope]
    exact pred w (literal w v b) (fun x=>by rw [DAG.sem.eq_1 D x i,h];rfl)
  | const b=>
    have scope:D.scope i=∅:=by rw [DAG.scope.eq_1 D i,h];rfl
    rw [scope]
    exact pred w (const w b) (fun x=>by rw [DAG.sem.eq_1 D x i,h];rfl)
  | branch op c=>
    have a:=node hd (down i (c false))
    have b:=node hd (down i (c true))
    cases op
    · have L:=pad_ok w a (D.scope_kid h false)
      have R:=pad_ok w b (D.scope_kid h true)
      exact pred w (PermissionWeightedScope.add w L R) (fun x=>by rw [DAG.sem.eq_1 D x i,h];simp only [Gate.sem,Bool.exists_bool])
    · have join:=mul w a b (hd i c h)
      have eq:D.scope i=D.scope (down i (c false))∪D.scope (down i (c true)):=by rw [DAG.scope.eq_1 D i,h];rfl
      rw [eq]
      exact pred w join (fun x=>by rw [DAG.sem.eq_1 D x i,h];simp only [Gate.sem,Bool.forall_bool])
termination_by i.val
decreasing_by all_goals exact (c _).isLt

variable [Fintype V]
def output:QPoly J:=pad w (compute w D D.root) (D.scope D.root) univ
theorem top (hd:D.Decomp):Rep w (output w D) univ (fun x=>D.sem x D.root):=pad_ok w (node w D hd _) (subset_univ _)
theorem existential {W:Type}[DecidableEq W](A:DAG (V⊕W) g)(hd:A.Decomp)(m:J→₀ℕ):
    m∈(output w A.project).support ↔ ∃x:V→Bool,(∃y:W→Bool,A.sem (Sum.elim x y) A.root) ∧ label w univ x=m:=by
  rw [(top w A.project (A.project_decomp hd)).2.2]
  exact exists_congr (fun x=>and_congr_left (fun _=>A.project_sem hd A.root x))

#print axioms free_ok
#print axioms node
#print axioms existential
end
end Paper7.PermissionScopeSmoothing
