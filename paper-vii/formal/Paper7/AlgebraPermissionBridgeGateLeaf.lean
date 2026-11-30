import Paper7.AlgebraPermissionBridgeGateReach

/-! Bounded-fan-in gate programs for the actual endpoint degree and
complete-block tests, and all bridge candidates on a numbered graph. -/
namespace Paper7.PermissionBridgeGateLeaf
open Finset BooleanExpressions TruthComposition TruthInlining PermissionBridgeReach PermissionBridgeGateTables
  PermissionBridgeGateReach PermissionBridgeLeaf PermissionBridgeLocal PermissionBridgeCycles

variable {n K:ℕ} {I:Type}

def every (f:Fin n→Expr I):Expr I:=BooleanExpressions.all (List.ofFn f)
def some_ (f:Fin n→Expr I):Expr I:=HamiltonianReachCircuit.anyExpr (List.ofFn f)

theorem all_true (f:Fin n→Expr I)(x:I→Bool):(every f).eval x=true ↔ ∀i,(f i).eval x=true:=by
  simp [every,BooleanExpressions.all_eval]

theorem some_true (f:Fin n→Expr I)(x:I→Bool):(some_ f).eval x=true ↔ ∃i,(f i).eval x=true:=by
  simp [some_,HamiltonianReachCircuit.anyExpr_eval]

theorem all_bound (f:Fin n→Expr I)(b:ℕ)(small:∀i,(f i).charge≤b):(every f).charge≤n*(b+2)+1:=by
  simp only [every,BooleanExpressions.all_charge,List.length_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  have h:∑i,(f i).charge≤n*b:=(sum_le_sum (fun i _=>small i)).trans_eq (by simp)
  rw [Nat.mul_add];omega

theorem some_bound (f:Fin n→Expr I)(b:ℕ)(small:∀i,(f i).charge≤b):(some_ f).charge≤n*(b+3)+1:=by
  simp only [some_,HamiltonianReachCircuit.anyExpr_charge,List.length_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  have h:∑i,(f i).charge≤n*b:=(sum_le_sum (fun i _=>small i)).trans_eq (by simp)
  rw [Nat.mul_add];omega

def degree (a d:Fin n):Expr (Pair n):=every (fun x=>.and
  (if x=a then .constant true else some_ (fun y=>.input (y,x)))
  (if x=d then .constant true else some_ (fun y=>.input (x,y))))

theorem degree_bit (G:Graph (Fin n))(a d:Fin n):
    (degree a d).eval (fun p=>G p.1 p.2)=true ↔
      (∀x,x≠a→∃y,G y x=true) ∧ (∀x,x≠d→∃y,G x y=true):=by
  rw [degree,all_true,←forall_and]
  apply forall_congr';intro x
  by_cases eq:x=a <;> by_cases last:x=d <;> simp only [if_pos,eq,last,Expr.eval,Bool.and_eq_true] <;> simp_all [some_true,Expr.eval]

theorem degree_size (a d:Fin n):(degree a d).charge≤n*(2*(n*4+1)+4)+1:=by
  apply all_bound (b:=2*(n*4+1)+2)
  intro x
  have bit(f:Fin n→Pair n):(some_ (fun y=>Expr.input (f y))).charge≤n*4+1:=some_bound _ 1 (fun _=>le_refl _)
  have hi:(if x=a then Expr.constant true else some_ (fun y:Fin n=>Expr.input (y,x))).charge≤n*4+1:=by
    split;change 1≤_;omega;exact bit _
  have ho:(if x=d then Expr.constant true else some_ (fun y:Fin n=>Expr.input (x,y))).charge≤n*4+1:=by
    split;change 1≤_;omega;exact bit _
  simp only [Expr.charge];omega

def clique (a d:Fin n):Expr (Pair n):=every (fun x=>every (fun y=>
  if x≠d ∧ y≠a ∧ x≠y ∧ (x≠a ∨ y≠d) then .input (x,y) else .constant true))

theorem clique_bit (G:Graph (Fin n))(a d:Fin n):
    (clique a d).eval (fun p=>G p.1 p.2)=complete G a d:=by
  apply Bool.eq_iff_iff.mpr
  simp only [clique,all_true,complete,decide_eq_true_eq]
  constructor
  · intro on x y hd ha ne middle
    have h:x≠d ∧ y≠a ∧ x≠y ∧ (x≠a ∨ y≠d):=⟨hd,ha,ne,middle⟩
    simpa only [if_pos h,Expr.eval] using on x y
  · intro law x y;split
    next h=>exact law x y h.1 h.2.1 h.2.2.1 h.2.2.2
    next=>rfl

theorem clique_size (a d:Fin n):(clique a d).charge≤n*(n*3+3)+1:=by
  change _≤n*((n*3+1)+2)+1
  apply all_bound (b:=n*3+1);intro x
  apply all_bound (b:=1);intro y;split <;> exact le_refl _

def flags (e:Option (Pair n)):Bundle (Pair n) (n*n):=bundle (n*n) (fun i=>
  let p:=finProdFinEquiv.symm i;bridge e p.1 p.2)

theorem flag_value (G:Graph (Fin n))(e:Option (Pair n))(j k:Fin n):
    result (flags e) (fun p=>G p.1 p.2) j k=isBridge (dropArc e G) j k:=by
  simp only [result,flags,bundle_correct,Equiv.symm_apply_apply,bridge_bit]

theorem flags_size (e:Option (Pair n)):(flags e).length≤n^2*(atMost n+6):=by
  rw [flags,bundle_length]
  exact (sum_le_sum (fun i _=>bridge_size e (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).trans_eq (by simp [pow_two])

#print axioms degree_bit
#print axioms degree_size
#print axioms clique_bit
#print axioms clique_size
#print axioms flag_value
#print axioms flags_size
end Paper7.PermissionBridgeGateLeaf
