import Paper7.AlgebraPermissionBridgeGateTiny

/-! The complete original endpoint leaf, assembled from bits rather
than oracle predicates. Its gate invoice follows the branch actually
taken and counts the arithmetic code as well as structural tests. -/
namespace Paper7.PermissionBridgeGateNode
open Finset CopyCuts TruthComposition TruthInlining BooleanExpressions WordSimulation BinaryPanel
  PermissionBridgeReach PermissionBridgeCycles PermissionBridgeGateTables PermissionBridgeGateLeaf
  PermissionBridgeGateReach PermissionBridgeGateTiny PermissionBridgeBrute PermissionBridgeArithmetic
  PermissionBridgeLeaf PermissionBridgeLocal

variable {n N:ℕ}

def connected (e b:Option (Pair n))(a:Fin n):Circuit (Pair n):=
  let R:=compute e b a
  let C:=ofExpr (every (fun j:Fin n=>Expr.input j))
  let A:=expand R.body (fun j=>.inr (R.outputs j)) C.body
  ⟨A.length,A.body,A.fresh C.output⟩

theorem connected_bit (G:Graph (Fin n))(e b:Option (Pair n))(a:Fin n):
    (connected e b a).eval (fun t=>G t.1 t.2)=true ↔ component (shadowGraph e b G) a=univ:=by
  let R:=compute e b a
  let C:=ofExpr (every (fun j:Fin n=>Expr.input j))
  let map_:Fin n→(Pair n)⊕Fin R.length:=fun j=>.inr (R.outputs j)
  let bits(t:Pair n):=G t.1 t.2
  have cc: (connected e b a).eval bits=C.eval (output R G):=(expand_correct R.body map_ C.body bits).2 C.output
  rw [cc,show C= _ from rfl,ofExpr_eval,all_true]
  change (∀j,output R G j=true) ↔ _
  simp only [R,PermissionBridgeGateReach.exact_]
  exact ⟨eq_univ_of_forall,fun h j=>h ▸ mem_univ j⟩

theorem connected_size (e b:Option (Pair n))(a:Fin n):(connected e b a).length≤atMost n+3*n+1:=by
  simp only [connected,expand_length,ofExpr_length]
  exact (Nat.add_le_add (gates e b a) (all_bound (fun j:Fin n=>Expr.input j) 1 (fun _=>le_refl _))).trans_eq (by ring)

def pass (a d:Fin n):Circuit (Pair n):=combine (·&&·) (connected none none a) (ofExpr (degree a d))

theorem pass_bit (G:Graph (Fin n))(a d:Fin n):(pass a d).eval (fun t=>G t.1 t.2)=passes G a d:=by
  apply Bool.eq_iff_iff.mpr
  simp only [pass,combine_eval,Bool.and_eq_true,connected_bit,ofExpr_eval,degree_bit,passes,decide_eq_true_eq]
  rfl

def passBudget(n:ℕ):ℕ:=atMost n+3*n+1+n*(2*(n*4+1)+4)+2

theorem pass_size (a d:Fin n):(pass a d).length≤passBudget n:=by
  simp only [pass,combine_length,ofExpr_length,passBudget]
  have x:=connected_size (none:Option (Pair n)) none a;have y:=degree_size a d;omega

structure Work (α:Type) where
  answer:α
  gates:ℕ

def word {I:Type} {w:ℕ}(C:Code I w)(x:I→Bool):Work ℕ:=⟨decode (C.run x),C.gates+w⟩

def count (N:ℕ)(a d:Fin n)(G:Graph (Fin n)):Work (Option ℕ):=
  let bits:=fun t:Pair n=>G t.1 t.2;let w:=PermissionBridgeWords.width N;let P:=pass a d
  if P.eval bits then
    if a=d then ⟨some (if n=1 then 1 else 0),P.length⟩
    else if n≤6 then let t:=word (tiny w a (some d)) bits;⟨some t.answer,P.length+t.gates⟩
    else let c:=ofExpr (clique a d);if c.eval bits then
      let t:=word (factorial (I:=Unit) w (n-2)) (fun _=>false);⟨some t.answer,P.length+c.length+t.gates⟩
    else ⟨none,P.length+c.length⟩
  else ⟨some 0,P.length⟩

theorem count_correct (G:Graph (Fin n))(a d:Fin n)(hn:n≤N):(count N a d G).answer=leaf G a d:=by
  simp only [count,pass_bit,leaf,localCount,Fintype.card_fin,ofExpr_eval,clique_bit]
  split
  next=>
    split
    next=>rfl
    next=>split
          next=>
            simp only [word,path_word,Option.some.injEq]
            apply PermissionBridgeArithmetic.read
            have h:=@PermissionBridgeWords.path_count (Fin n) _ _ G a d N (by simpa using hn)
            simpa only [←PermissionBridgeBrute.path_count] using h
          next=>split
                next=>simp only [word,exact_factorial _ _ ((Nat.sub_le n 2).trans hn)]
                next=>rfl
  next=>rfl

def nodeBudget(n w:ℕ):ℕ:=passBudget n+n*(n*3+3)+1+
    (w+720*(3*n+1+w+gateBudget w)+w)+(w+n*(w+gateBudget w)+w)

theorem count_cost (G:Graph (Fin n))(a d:Fin n):(count N a d G).gates≤nodeBudget n (PermissionBridgeWords.width N):=by
  have hp:=pass_size a d
  have qc:=clique_size a d
  have fact:=factorial_size (I:=Unit) (B:=PermissionBridgeWords.width N) (n-2)
  have cap:=Nat.mul_le_mul_right (PermissionBridgeWords.width N+gateBudget (PermissionBridgeWords.width N)) (Nat.sub_le n 2)
  simp only [count,ofExpr_length,nodeBudget,word]
  split
  next=>split
        next=>dsimp only;omega
        next=>split
              next tiny_=>have bound:=tiny_size (w:=PermissionBridgeWords.width N) a (some d) tiny_;dsimp only;omega
              next=>split <;> dsimp only <;> omega
  next=>dsimp only;omega

#print axioms connected_bit
#print axioms pass_bit
#print axioms count_correct
#print axioms count_cost
end Paper7.PermissionBridgeGateNode
