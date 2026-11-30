import Paper7.DNNFLowerBound
import Paper7.BooleanExpressions

/-! Linear central NAND size for precisely the graph predicate used by the
DNNF lower bound. Both sizes refer to real programs with named primary inputs. -/

namespace Paper7.DNNF

open scoped BigOperators
open Paper7.BooleanExpressions Paper7.SharedCircuit

variable {V : Type} [DecidableEq V] [Fintype V]

def Graph.edges (G : Graph V) : Finset (V × V) :=
  Finset.univ.biUnion fun a => (G.adj a).image (fun b => (a,b))

theorem Graph.mem_edges (G : Graph V) (a b : V) : (a,b)∈G.edges ↔ b∈G.adj a := by simp [edges]

theorem Graph.edges_card (G : Graph V) (Δ : ℕ) (hd : ∀ a, (G.adj a).card≤Δ) :
    G.edges.card ≤ Fintype.card V*Δ := by
  unfold edges
  calc
    _ ≤ ∑ a : V, ((G.adj a).image (fun b => (a,b))).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : V, Δ := Finset.sum_le_sum (fun a _ => Finset.card_image_le.trans (hd a))
    _ = _ := by simp

def edgeExpr (e : V × V) : Expr V := .or (.input e.1) (.input e.2)

noncomputable def Graph.expr (G : Graph V) : Expr V := all (G.edges.toList.map edgeExpr)

theorem Graph.expr_eval (G : Graph V) (x : V → Bool) : (G.expr.eval x=true) ↔ G.pos x := by
  simp only [expr, all_eval,List.forall_mem_map,Finset.mem_toList]
  constructor
  · intro h a b he
    simpa [edgeExpr,Expr.eval] using h (a,b) ((G.mem_edges a b).2 he)
  · rintro h ⟨a,b⟩ he
    simpa [edgeExpr,Expr.eval] using h a b ((G.mem_edges a b).1 he)

theorem Graph.expr_charge (G : Graph V) : G.expr.charge=7*G.edges.card+1 := by
  have hc (E : List (V×V)) : ((E.map edgeExpr).map Expr.charge).sum=5*E.length := by
    induction E with
    | nil => rfl
    | cons e es ih => simp [edgeExpr,Expr.charge] at ih ⊢; omega
  rw [expr,all_charge,hc]
  simp
  omega

theorem Graph.central_circuit (G : Graph V) (Δ : ℕ) (hd : ∀ v, (G.adj v).card≤Δ) :
    ∃ (s : ℕ) (P : Program (BoolGate V) s) (out : Fin s), s≤7*(Fintype.card V*Δ)+1 ∧
      ∀ x, P.run (BoolGate.interpret x) out=true ↔ G.pos x := by
  obtain ⟨s,P,out,hs,he⟩ := expression_circuit G.expr
  refine ⟨s,P,out,?_,fun x => by rw [he]; exact G.expr_eval x⟩
  rw [hs,G.expr_charge]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.edges_card Δ hd)) 1

end Paper7.DNNF

#print axioms Paper7.DNNF.Graph.central_circuit
