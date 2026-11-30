import Paper7.DNNFExplicitPrintedSemantics
import Paper7.DNNFExplicitGeneratorMachine
import Paper7.DNNFExplicitSeparation

set_option exponentiation.threshold 1024

namespace Paper7.DNNF.Explicit.Printed
open Paper7.BooleanExpressions Paper7.SharedCircuit

/-- Each pin is one original Boolean parameter; every remaining sign is positive. -/
def formula (N : ℕ) (σ : Square N→Bool) : Std.Sat.CNF (Square N) :=
  ((vertices N).map fun v=>[(v,σ v)]) ++
    (((entries N).map (edge N)).map fun e=>[(e.1,true),(e.2,true)])

theorem formula_sat (N : ℕ) [NeZero N] (σ x : Square N→Bool) :
    Std.Sat.CNF.Sat x (formula N σ)↔x=σ ∧ (graph N).pos σ := by
  have h:Std.Sat.CNF.Sat x (formula N σ)↔
      (∀v∈vertices N,x v=σ v) ∧
        (∀e∈(entries N).map (edge N),x e.1=true∨x e.2=true):=by
    unfold formula
    generalize (entries N).map (edge N)=es
    simp [Std.Sat.CNF.sat_def,Std.Sat.CNF.eval,List.all_eq_true]
  rw [h,entries_pos]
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
theorem formula_count (N : ℕ) [NeZero N] (σ : Square N→Bool) :
    PinnedCNF.modelCount (formula N σ)=if (graph N).pos σ then 1 else 0 := by
  classical
  unfold PinnedCNF.modelCount
  split_ifs with h
  · calc
      _=({σ}:Finset (Square N→Bool)).card:=by
        congr 1
        ext x
        simp [←Std.Sat.CNF.sat_def,formula_sat,h]
      _=1:=by simp
  · calc
      _=(∅:Finset (Square N→Bool)).card:=by
        congr 1
        ext x
        simp [←Std.Sat.CNF.sat_def,formula_sat,h]
      _=0:=rfl

theorem formula_size (N : ℕ) (σ : Square N→Bool) : (formula N σ).length≤5*(N*N) := by
  have h:=entries_length N
  simp only [formula,List.length_append,List.length_map,vertices_length]
  omega

theorem formula_width (N : ℕ) (σ : Square N→Bool) :
    ∀c∈formula N σ,c.length≤2 := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
    simp
  · obtain ⟨e,_,rfl⟩:=List.mem_map.mp h
    simp

def expr (N : ℕ) : Expr (Square N) := all (((entries N).map (edge N)).map edgeExpr)

theorem expr_eval (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (expr N).eval x=true↔(graph N).pos x := by
  simp only [expr,all_eval,List.forall_mem_map,edgeExpr,Expr.eval,Bool.or_eq_true]
  simpa only [List.forall_mem_map] using entries_pos N x

theorem expr_charge (N : ℕ) : (expr N).charge=7*(entries N).length+1 := by
  have h (l : List (Square N×Square N)) :
      ((l.map edgeExpr).map Expr.charge).sum=5*l.length:=by
    induction l with
    | nil=>rfl
    | cons e l ih=>simp [edgeExpr,Expr.charge] at ih ⊢;omega
  rw [expr,all_charge,h]
  simp only [List.length_map]
  omega

def program (N : ℕ) : Built (Square N) 0 := build (expr N) .empty

theorem program_size (N : ℕ) : (program N).length≤28*(N*N)+1 := by
  have h:=entries_length N
  simp only [program,build_length,Nat.zero_add,expr_charge]
  omega

theorem program_output (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (program N).body.run (BoolGate.interpret x) (program N).output=true↔
      PinnedCNF.modelCount (formula N x)=1 := by
  classical
  unfold program
  rw [(build_correct (expr N) .empty x).2,expr_eval,formula_count]
  split_ifs <;> simp_all

theorem exponential (N : ℕ) [NeZero N] (hn : 2≤N*N)
    {W : Type} [DecidableEq W] {g : ℕ} (D : DAG (Square N⊕W) g)
    (decomp : D.Decomp)
    (correct : ∀x,(∃y,D.sem (Sum.elim x y) D.root)↔
      PinnedCNF.modelCount (formula N x)=1) :
    separationBase^(N*N/separationScale)≤3*(g:ℝ)+1 := by
  apply explicit_exponential N hn D decomp
  intro x
  rw [correct,formula_count,listFormula_count]

/-- The machine prints the encoded edge records of this same CNF. -/
theorem generated_edges (N : ℕ) :
    ∃t,t≤N.size*(4*N+3)+1024*(N+1)^4+5 ∧
      WordSimulation.MultiTape.run Generation.machine
        (Generation.initial (WordSimulation.MultiTape.BinaryLoader.binary N)) t=
          Generation.final (WordSimulation.MultiTape.BinaryLoader.binary N) ∧
      ∀z h,(Generation.final (WordSimulation.MultiTape.BinaryLoader.binary N)).tape 13 z h=
        CounterBank.digits (WordSimulation.MultiTape.Streaming.sym none
          ((entries N).flatMap edgeWord) z) h := by
  obtain ⟨t,bound,actual,_,printed⟩:=Generation.binary_run N
  exact ⟨t,bound,actual,by simpa only [graph_code] using printed⟩

#print axioms formula_count
#print axioms exponential
#print axioms generated_edges
end Paper7.DNNF.Explicit.Printed
