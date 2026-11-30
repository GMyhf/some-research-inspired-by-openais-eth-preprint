import Paper7.HamiltonianReach
import Paper7.TruthInlining

/-! Actual shared Boolean DAG implementing all bounded reachability rows.
Every later row reads the shared previous layer, rather than unfolding it. -/

namespace Paper7.HamiltonianReachCircuit

open SharedCircuit TruthComposition TruthInlining BooleanExpressions

variable {E : Type} {N : ℕ}

def anyExpr {I : Type} : List (Expr I) → Expr I
  | [] => .constant false
  | e::es => .or e (anyExpr es)

theorem anyExpr_eval {I : Type} (es : List (Expr I)) (x : I → Bool) :
    (anyExpr es).eval x=true ↔ ∃ e∈es, e.eval x=true := by
  induction es with
  | nil => simp [anyExpr,Expr.eval]
  | cons e es ih => simp [anyExpr,Expr.eval,ih]

theorem anyExpr_charge {I : Type} (es : List (Expr I)) :
    (anyExpr es).charge=(es.map Expr.charge).sum+3*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [anyExpr,Expr.charge,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

def rowExpr (src : E → Fin N) (incoming : Fin N → List E) (v : Fin N) : Expr (E ⊕ Fin N) :=
  .or (.input (.inr v)) (anyExpr ((incoming v).map
    (fun e => .and (.input (.inr (src e))) (.input (.inl e)))))

theorem rowExpr_eval (src : E → Fin N) (incoming : Fin N → List E) (v : Fin N)
    (z : E → Bool) (r : Fin N → Bool) :
    (rowExpr src incoming v).eval (Sum.elim z r)=HamiltonianReach.rows src incoming z r v := by
  apply Bool.eq_iff_iff.mpr
  simp [rowExpr,Expr.eval,anyExpr_eval,HamiltonianReach.rows,List.any_eq_true]

theorem rowExpr_charge (src : E → Fin N) (incoming : Fin N → List E) (v : Fin N) :
    (rowExpr src incoming v).charge=7*(incoming v).length+5 := by
  simp [rowExpr,Expr.charge,anyExpr_charge,List.map_map,Function.comp_def]
  omega

def rowBundle (src : E → Fin N) (incoming : Fin N → List E) : Bundle (E ⊕ Fin N) N :=
  bundle N (fun v => ofExpr (rowExpr src incoming v))

theorem rowBundle_length (src : E → Fin N) (incoming : Fin N → List E) :
    (rowBundle src incoming).length=7*(∑ v, (incoming v).length)+5*N := by
  simp [rowBundle,bundle_length,ofExpr_length,rowExpr_charge,Finset.sum_add_distrib,
    Finset.mul_sum,Nat.mul_comm]

theorem rowBundle_value (src : E → Fin N) (incoming : Fin N → List E)
    (z : E → Bool) (r : Fin N → Bool) (v : Fin N) :
    (rowBundle src incoming).body.run (TruthCNF.Gate.value (Sum.elim z r))
      ((rowBundle src incoming).outputs v)=HamiltonianReach.rows src incoming z r v := by
  rw [rowBundle,bundle_correct,ofExpr_eval,rowExpr_eval]

def compute (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N) : ℕ → Bundle E N
  | 0 => bundle N (fun v => TruthComposition.constant (decide (v=root)))
  | t+1 =>
    let p := compute src incoming root t
    let q := rowBundle src incoming
    let a := expand p.body (Sum.map id p.outputs) q.body
    ⟨a.length,a.body,fun v => a.fresh (q.outputs v)⟩

theorem compute_length (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N) (t : ℕ) :
    (compute src incoming root t).length=N+t*(7*(∑ v, (incoming v).length)+5*N) := by
  induction t with
  | zero => simp [compute,bundle_length,TruthComposition.constant]
  | succ t ih => simp only [compute,expand_length,ih,rowBundle_length,Nat.succ_mul]; omega

theorem compute_correct (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N)
    (t : ℕ) (z : E → Bool) (v : Fin N) :
    (compute src incoming root t).body.run (TruthCNF.Gate.value z)
      ((compute src incoming root t).outputs v)=HamiltonianReach.reach src incoming root z t v := by
  induction t generalizing v with
  | zero => exact bundle_correct N _ z v
  | succ t ih =>
    let p := compute src incoming root t
    let q := rowBundle src incoming
    have h := (expand_correct p.body (Sum.map id p.outputs) q.body z).2 (q.outputs v)
    have hx : (fun j => Sum.elim z (p.body.run (TruthCNF.Gate.value z)) (Sum.map id p.outputs j))=
        Sum.elim z (HamiltonianReach.reach src incoming root z t) := by
      funext j
      cases j with
      | inl e => rfl
      | inr u => exact ih u
    change (expand p.body (Sum.map id p.outputs) q.body).body.run (TruthCNF.Gate.value z)
      ((expand p.body (Sum.map id p.outputs) q.body).fresh (q.outputs v))=_
    rw [h,hx,rowBundle_value]
    rfl

def finish (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N) : Circuit E :=
  let p := compute src incoming root (N-1)
  let q := ofExpr (BooleanExpressions.all (List.ofFn (fun v : Fin N => Expr.input v)))
  let a := expand p.body (fun v => .inr (p.outputs v)) q.body
  ⟨a.length,a.body,a.fresh q.output⟩

theorem finish_length (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N) :
    (finish src incoming root).length=
      4*N+1+(N-1)*(7*(∑ v, (incoming v).length)+5*N) := by
  simp [finish,expand_length,compute_length,ofExpr_length,BooleanExpressions.all_charge,
    Expr.charge,List.sum_ofFn]
  omega

theorem finish_correct (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N)
    (z : E → Bool) : (finish src incoming root).eval z=true ↔
      ∀ v, HamiltonianReach.reach src incoming root z (N-1) v=true := by
  let p := compute src incoming root (N-1)
  let q := ofExpr (BooleanExpressions.all (List.ofFn (fun v : Fin N => Expr.input v)))
  have h := (expand_correct p.body (fun v => Sum.inr (p.outputs v)) q.body z).2 q.output
  have hx : (fun v => Sum.elim z (p.body.run (TruthCNF.Gate.value z)) (Sum.inr (p.outputs v)))=
      HamiltonianReach.reach src incoming root z (N-1) := by
    funext v
    exact compute_correct src incoming root (N-1) z v
  change (expand p.body (fun v => Sum.inr (p.outputs v)) q.body).body.run (TruthCNF.Gate.value z)
    ((expand p.body (fun v => Sum.inr (p.outputs v)) q.body).fresh q.output)=true ↔ _
  rw [h,hx]
  change q.eval (HamiltonianReach.reach src incoming root z (N-1))=true ↔ _
  simp [q,ofExpr_eval,BooleanExpressions.all_eval,Expr.eval]

#print axioms rowBundle_length
#print axioms compute_length
#print axioms compute_correct
#print axioms finish_length
#print axioms finish_correct

end Paper7.HamiltonianReachCircuit
