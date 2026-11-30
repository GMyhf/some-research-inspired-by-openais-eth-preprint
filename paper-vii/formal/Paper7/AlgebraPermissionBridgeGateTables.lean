import Paper7.AlgebraPermissionBridgeTerminal
import Paper7.HamiltonianReachCircuit

/-! Compile the original positive CNF bundles, directed arc deletion and
unordered shadow masks into actual shared Boolean circuits. -/
namespace Paper7.PermissionBridgeGateTables
open Finset CopyCuts BooleanExpressions TruthComposition TruthInlining PermissionBridgeReach PermissionBridgeTerminal

variable {n K:ℕ} {I:Type}

def table (c:Fin n→Fin n→Expr I):Bundle I (n*n):=bundle (n*n) (fun i=>let xy:=finProdFinEquiv.symm i;ofExpr (c xy.1 xy.2))

def result (B:Bundle I (n*n))(x:I→Bool)(u v:Fin n):=B.body.run (TruthCNF.Gate.value x) (B.outputs (finProdFinEquiv (u,v)))

theorem read (c:Fin n→Fin n→Expr I)(x:I→Bool)(u v:Fin n):result (table c) x u v=(c u v).eval x:=by
  simp only [result,table,bundle_correct,ofExpr_eval,Equiv.symm_apply_apply]

theorem size (c:Fin n→Fin n→Expr I)(b:ℕ)(cost:∀u v,(c u v).charge≤b):(table c).length≤n^2*b:=by
  rw [table,bundle_length]
  calc
    _≤∑_i:Fin (n*n),b:=sum_le_sum (fun i _=>by rw [ofExpr_length];apply cost)
    _=_:=by simp [pow_two]

def permission (u v:Fin n):Expr (Port n K):=if ne:u≠v then
    BooleanExpressions.all (List.ofFn (fun j:Fin K=>Expr.input (⟨(u,v),decide_eq_true ne⟩,j)))
  else .constant false

theorem physical (x:Port n K→Bool)(u v:Fin n):
    result (table (permission (K:=K))) x u v=originalGraph x u v:=by
  rw [read];unfold permission originalGraph
  split
  next ne=>apply Bool.eq_iff_iff.mpr;simp [BooleanExpressions.all_eval,Expr.eval]
  next=>rfl

theorem physical_size: (table (permission (n:=n) (K:=K))).length≤n^2*(3*K+1):=by
  apply size;intro u v;unfold permission;split
  next=>simp [BooleanExpressions.all_charge,Expr.charge,List.sum_ofFn];omega
  next=>change 1≤_;omega

abbrev Pair (n:ℕ):=Fin n×Fin n

def arc (e:Option (Pair n))(x y:Fin n):Expr (Pair n):=
  if e=some (x,y) then .constant false else .input (x,y)

def dropArc (e:Option (Pair n))(G:Graph (Fin n)):Graph (Fin n):=
  match e with | none=>G | some p=>delete G p.1 p.2

theorem directed (e:Option (Pair n))(G:Graph (Fin n))(x y:Fin n):
    (arc e x y).eval (fun p=>G p.1 p.2)=dropArc e G x y:=by
  cases e with
  | none=>rfl
  | some p=>
    by_cases eq:p=(x,y)
    · subst p;simp [arc,dropArc,delete,Expr.eval]
    · have ne:¬(x=p.1 ∧ y=p.2):=fun h=>eq (Prod.ext h.1.symm h.2.symm)
      simp [arc,eq,ne,dropArc,delete,Expr.eval]

def mask (e b:Option (Pair n))(x y:Fin n):Expr (Pair n):=
    if b=some (x,y) ∨ b=some (y,x) then .constant false else .or (arc e x y) (arc e y x)

def shadowGraph (e b:Option (Pair n))(G:Graph (Fin n)):Graph (Fin n):=
  let D:=shadow (dropArc e G)
  match b with | none=>D | some p=>removePair D p.1 p.2

theorem shadow_value (e b:Option (Pair n))(G:Graph (Fin n))(x y:Fin n):
    (mask e b x y).eval (fun p=>G p.1 p.2)=shadowGraph e b G x y:=by
  cases b with
  | none=>simp [mask,Expr.eval,directed,shadowGraph,shadow]
  | some p=>
    by_cases eq:p=(x,y) ∨ p=(y,x)
    · rcases eq with rfl|rfl <;> simp [mask,Expr.eval,shadowGraph,removePair]
    · have ne:¬((x=p.1 ∧ y=p.2) ∨ (x=p.2 ∧ y=p.1)):=by
        rintro (h|h)
        · exact eq (Or.inl (Prod.ext h.1.symm h.2.symm))
        · exact eq (Or.inr (Prod.ext h.2.symm h.1.symm))
      simp [mask,eq,ne,Expr.eval,directed,shadowGraph,removePair,shadow]

theorem mask_size (e b:Option (Pair n)):(table (mask e b)).length≤n^2*5:=by
  apply size;intro x y
  have unit(i j:Fin n):(arc e i j).charge=1:=by unfold arc;split <;> rfl
  unfold mask;split
  · change 1≤5;decide
  · simp [Expr.charge,unit]

#print axioms physical
#print axioms physical_size
#print axioms directed
#print axioms shadow_value
#print axioms mask_size
end Paper7.PermissionBridgeGateTables
