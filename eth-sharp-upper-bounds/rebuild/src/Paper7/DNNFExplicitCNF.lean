import Paper7.DNNFExplicitLists
import Paper7.DNNFPinnedFormula

namespace Paper7.DNNF.Explicit
open Paper7.BooleanExpressions Paper7.SharedCircuit

def listFormula (N : ℕ) (σ : Square N→Bool) : Std.Sat.CNF (Square N) :=
  ((vertices N).map fun v=>[(v,σ v)]) ++
    ((edgeList N).map fun e=>[(e.1,true),(e.2,true)])

theorem listFormula_sat (N : ℕ) [NeZero N] (σ x : Square N→Bool) :
    Std.Sat.CNF.Sat x (listFormula N σ)↔x=σ ∧ (graph N).pos σ := by
  have h:Std.Sat.CNF.Sat x (listFormula N σ)↔
      (∀v∈vertices N,x v=σ v) ∧ (∀e∈edgeList N,x e.1=true∨x e.2=true):=by
    simp [Std.Sat.CNF.sat_def,listFormula,Std.Sat.CNF.eval,List.all_eq_true]
  rw [h,edgeList_pos]
  have pins:(∀v∈vertices N,x v=σ v)↔x=σ:=by
    constructor
    · intro h
      exact funext (fun v=>h v (vertices_complete N v))
    · intro eq
      subst x
      simp
  rw [pins]
  constructor
  · rintro ⟨eq,hx⟩
    exact ⟨eq,by simpa [eq] using hx⟩
  · rintro ⟨eq,hσ⟩
    exact ⟨eq,by simpa [eq] using hσ⟩

open scoped Classical in
theorem listFormula_count (N : ℕ) [NeZero N] (σ : Square N→Bool) :
    PinnedCNF.modelCount (listFormula N σ)=if (graph N).pos σ then 1 else 0 := by
  classical
  unfold PinnedCNF.modelCount
  split_ifs with h
  · calc
      _=({σ}:Finset (Square N→Bool)).card:=by
        congr 1
        ext x
        simp [←Std.Sat.CNF.sat_def,listFormula_sat,h]
      _=1:=by simp
  · calc
      _=(∅:Finset (Square N→Bool)).card:=by
        congr 1
        ext x
        simp [←Std.Sat.CNF.sat_def,listFormula_sat,h]
      _=0:=rfl

theorem listFormula_size (N : ℕ) (σ : Square N→Bool) :
    (listFormula N σ).length≤11*(N*N) := by
  have h:=edgeList_length N
  simp only [listFormula,List.length_append,List.length_map,vertices_length]
  omega

theorem listFormula_width (N : ℕ) (σ : Square N→Bool) :
    ∀c∈listFormula N σ,c.length≤2 := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
    simp
  · obtain ⟨e,_,rfl⟩:=List.mem_map.mp h
    simp

def listExpr (N : ℕ) : Expr (Square N) := all ((edgeList N).map edgeExpr)

theorem listExpr_eval (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (listExpr N).eval x=true↔(graph N).pos x := by
  simp only [listExpr,all_eval,List.forall_mem_map,edgeExpr,Expr.eval,Bool.or_eq_true]
  exact edgeList_pos N x

theorem listExpr_charge (N : ℕ) : (listExpr N).charge=7*(edgeList N).length+1 := by
  have h (l : List (Square N×Square N)) :
      ((l.map edgeExpr).map Expr.charge).sum=5*l.length:=by
    induction l with
    | nil=>rfl
    | cons e l ih=>simp [edgeExpr,Expr.charge] at ih ⊢;omega
  rw [listExpr,all_charge,h]
  simp only [List.length_map]
  omega

def listProgram (N : ℕ) : Built (Square N) 0 := build (listExpr N) .empty

theorem listProgram_size (N : ℕ) : (listProgram N).length≤70*(N*N)+1 := by
  have h:=edgeList_length N
  simp only [listProgram,build_length,Nat.zero_add,listExpr_charge]
  omega

theorem listProgram_output (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (listProgram N).body.run (BoolGate.interpret x) (listProgram N).output=true↔
      PinnedCNF.modelCount (listFormula N x)=1 := by
  classical
  unfold listProgram
  rw [(build_correct (listExpr N) .empty x).2,listExpr_eval,listFormula_count]
  split_ifs <;> simp_all

#print axioms listFormula_sat
#print axioms listFormula_count
#print axioms listProgram_output
end Paper7.DNNF.Explicit
