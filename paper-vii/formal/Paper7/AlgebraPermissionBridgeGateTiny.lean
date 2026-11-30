import Paper7.AlgebraPermissionBridgeGateLeaf
import Paper7.AlgebraPermissionBridgeArithmetic
import Paper7.TruthBlock
import Mathlib.Data.List.OfFn

/-! A real word circuit counts verified permutations on a tiny graph.
The template enumerates only vertex permutations. The adjacency bits
remain circuit inputs throughout the count. -/
namespace Paper7.PermissionBridgeGateTiny
open Finset Equiv TruthComposition TruthInlining BooleanExpressions WordSimulation BinaryPanel
  PermissionBridgeReach PermissionBridgeGateTables PermissionBridgeGateLeaf PermissionBridgeBrute

variable {n w:ℕ} {I:Type}

local instance : LinearOrder (Perm (Fin n)):=LinearOrder.lift' (fun p:Perm (Fin n)=>List.ofFn (fun i=>p i))
  (fun _ _ eq=>Equiv.ext (congrFun (List.ofFn_injective eq)))

def permutations (n:ℕ):List (Perm (Fin n)):=(univ:Finset (Perm (Fin n))).sort (·≤·)

theorem orders_length:(permutations n).length=n.factorial:=by simp [permutations,Fintype.card_perm]

def allowed (a:Fin n)(last:Option (Fin n))(p:Perm (Fin n)):Expr (Pair n):=
  if spanBit p a=true ∧ ∀ d,last=some d→p d=a then
    every (fun x=>if last=some x then .constant true else .input (x,p x)) else .constant false

theorem path_bit (G:Graph (Fin n))(a d:Fin n)(p:Perm (Fin n)):
    (allowed a (some d) p).eval (fun e=>G e.1 e.2)=true ↔ p∈paths G a d:=by
  rw [path_iff,←spans a p]
  have test:(spanBit p a=true ∧ ∀v,some d=some v→p v=a) ↔ spanBit p a=true ∧ p d=a:=by simp
  by_cases h:spanBit p a=true ∧ p d=a
  · rw [allowed,if_pos (test.mpr h),all_true]
    constructor
    · intro all;refine ⟨h.1,h.2,?_⟩;intro x ne
      simpa only [Option.some.injEq,if_neg ne.symm,Expr.eval] using all x
    · rintro ⟨_,_,law⟩ x
      by_cases eq:d=x
      · subst x;simp [Expr.eval]
      · simpa only [Option.some.injEq,if_neg eq,Expr.eval] using law x (Ne.symm eq)
  · rw [allowed,if_neg (fun c=>h (test.mp c))]
    constructor
    · intro impossible;contradiction
    · rintro ⟨yes,at_,_⟩;exact (h ⟨yes,at_⟩).elim

theorem cycle_bit (G:Graph (Fin n))(a:Fin n)(p:Perm (Fin n)):
    (allowed a none p).eval (fun e=>G e.1 e.2)=true ↔ p∈tours G a:=by
  rw [tour_iff,←spans a p];unfold allowed
  simp only [reduceCtorEq,false_implies,implies_true,and_true]
  by_cases h:spanBit p a=true <;> simp [h,all_true,Expr.eval]

theorem allowed_size (a:Fin n)(d:Option (Fin n))(p:Perm (Fin n)):(allowed a d p).charge≤3*n+1:=by
  unfold allowed;split
  · rw [Nat.mul_comm];apply all_bound (b:=1);intro x;split <;> exact le_refl _
  · change 1≤_;omega

def flag (w:ℕ)(C:TruthComposition.Circuit I):Code I w:=
  .seq (TruthBlock.circuit C) (Block.vector w (fun i=>if i.val=0 then .wire (fun _=>()) else .constant false))

theorem flag_run (C:TruthComposition.Circuit I)(x:I→Bool):
    (flag w C).run x=enc w ((C.eval x).toNat:ℕ):=by
  funext j
  change (Block.vector w (fun i=>if i.val=0 then Block.wire (fun _:Unit=>()) else .constant false)).run
      ((TruthBlock.circuit C).run x) j=_
  rw [Block.run_vector]
  have bit:=TruthBlock.circuit_value C x
  have positive:0<w:=lt_of_le_of_lt (Nat.zero_le _) j.isLt
  cases yes:C.eval x <;> by_cases at_:j.val=0 <;> simp [at_,yes,bit,enc,bits,Block.run,positive]

theorem flag_size (C:TruthComposition.Circuit I):(flag w C).gates≤C.length+w:=by
  unfold flag;rw [Block.gates,Block.gates_vector]
  have small (i:Fin w):((if i.val=0 then Block.wire (fun _:Unit=>()) else .constant false):Block Unit Unit).gates≤1:=by split <;> decide
  exact Nat.add_le_add (TruthBlock.circuit_cost C) ((sum_le_sum (fun i _=>small i)).trans_eq (by simp))

def total (w:ℕ): List (TruthComposition.Circuit I)→Code I w
  | []=>literal w 0
  | c::cs=>bind .add (flag w c) (total w cs)

theorem total_run (cs:List (TruthComposition.Circuit I))(x:I→Bool):
    (total w cs).run x=enc w ((cs.filter (fun c=>c.eval x)).length:ℕ):=by
  induction cs with
  | nil=>exact literal_run ..
  | cons c cs ih=>
    have eq:=bind_run .add (flag w c) (total w cs) x (flag_run c x) ih
    change _=enc w ((c.eval x).toNat+(cs.filter (fun t=>t.eval x)).length:ℤ) at eq
    rw [total,eq];congr 1;cases yes:c.eval x <;> simp [yes,List.filter];omega

theorem total_size (cs:List (TruthComposition.Circuit I))(b:ℕ)(size:∀c∈cs,c.length≤b):
    (total w cs).gates≤w+cs.length*(b+w+gateBudget w):=by
  induction cs with
  | nil=>simp [total,literal_cost]
  | cons c cs ih=>
    have local_:=flag_size (w:=w) c
    have cc:=size c (List.mem_cons_self ..)
    have tail_:=ih (fun j hj=>size j (List.mem_cons_of_mem _ hj))
    have step:=bind_cost .add (flag w c) (total w cs)
    rw [total,List.length_cons,Nat.succ_mul];omega

def tiny (w:ℕ)(a:Fin n)(d:Option (Fin n)):Code (Pair n) w:=
  total w ((permutations n).map (fun p=>ofExpr (allowed a d p)))

theorem tiny_size (a:Fin n)(d:Option (Fin n))(small:n≤6):(tiny w a d).gates≤w+720*(3*n+1+w+gateBudget w):=by
  have h:=total_size (w:=w) ((permutations n).map (fun p=>ofExpr (allowed a d p))) (3*n+1) (by
    intro c hc;obtain ⟨p,_,rfl⟩:=List.mem_map.mp hc;rw [ofExpr_length];exact allowed_size a d p)
  rw [List.length_map,orders_length] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.factorial_le small).trans (by decide))) _)

theorem census (a:Fin n)(d:Option (Fin n))(G:Graph (Fin n))(S:Finset (Perm (Fin n)))
    (agree:∀p,(allowed a d p).eval (fun e=>G e.1 e.2)=true ↔ p∈S):
    (tiny w a d).run (fun e=>G e.1 e.2)=enc w S.card:=by
  let good(p:Perm (Fin n)):=(ofExpr (allowed a d p)).eval (fun e=>G e.1 e.2)
  have law(p:Perm (Fin n)):good p=true ↔ p∈S:=by simpa only [good,ofExpr_eval] using agree p
  let xs:=(permutations n).filter good
  have nd:xs.Nodup:=(Finset.sort_nodup (·≤·) univ).filter _
  have eq:xs.toFinset=S:=by ext p;simp [xs,permutations,law]
  have h:xs.length=S.card:=by rw [←List.toFinset_card_of_nodup nd,eq]
  rw [tiny,total_run,List.filter_map,List.length_map]
  exact congrArg (fun j:ℕ=>enc w j) h

theorem path_word (G:Graph (Fin n))(a d:Fin n):
    (tiny w a (some d)).run (fun e=>G e.1 e.2)=enc w (paths G a d).card:=census a (some d) G _ (path_bit G a d)

theorem cycle_word (G:Graph (Fin n))(a:Fin n):
    (tiny w a none).run (fun e=>G e.1 e.2)=enc w (tours G a).card:=census a none G _ (cycle_bit G a)

#print axioms path_word
#print axioms cycle_word
#print axioms path_bit
#print axioms cycle_bit
#print axioms total_run
#print axioms tiny_size
end Paper7.PermissionBridgeGateTiny
