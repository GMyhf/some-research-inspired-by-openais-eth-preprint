import Paper7.FinitePrecisionIndexedCNF
import Paper7.FinitePrecisionIndexedPrograms

/-! Standalone binary M1 output: this uses the actual expression compiler
and the single traversal of its registers, with a constructive address
for each heterogeneous tuple of private comparison bits. -/

namespace Paper7.SerializedWeights

open SharedCircuit BooleanExpressions FiniteThreshold WeightedCNF DefinitionalCNF BitStream IndexedCNF
open scoped BigOperators

variable {r:ℕ} (w:Fin r→ℕ) (u:Fin r→Bool→ℕ) (F:CNF (Fin r))

def inputs : Input w ≃ Fin (r+∑i,w i) :=
  ((Equiv.refl _).sumCongr finSigmaFinEquiv).trans finSumFinEquiv

def buildSource : Built (Input w) 0 := build (WeightedCNF.formula w (fun i b=>digits (w i) (u i b)) (sourceExpr F)) .empty

def target := withOutput (buildSource w u F).body (buildSource w u F).output

def code := produce (inputs w) (@DefinitionalCNF.gateClauses _) (buildSource w u F).body (buildSource w u F).output

def budget := 5*(F.map List.length).sum+3*F.length+46*(∑i,w i)+14*r+4

theorem gates : (buildSource w u F).length≤budget w F := by
  exact (by
    rw [buildSource,build_length,Nat.zero_add,formula_charge]
    unfold budget
    have hh := sourceExpr_charge F
    omega)

theorem count (legal:∀i b,u i b<2^(w i)) :
    Nat.card {v:Input w⊕Fin (buildSource w u F).length→Bool // Holds (target w u F) v}=
      ∑x:Models F,∏i,u i (x.val i) := by
  classical
  unfold target
  rw [parsimonious_count]
  let S:=sourceExpr F
  let A:=WeightedCNF.formula w (fun i b=>digits (w i) (u i b)) S
  have he: {x:Input w→Bool // ((buildSource w u F).body.run (BoolGate.interpret x)) (buildSource w u F).output=true}=
      {x:Input w→Bool // A.eval x=true} := by
    congr 1;funext x
    exact congrArg (·=true) ((build_correct A .empty x).2)
  rw [he]
  change Nat.card {x:Input w→Bool // (WeightedCNF.formula w _ S).eval x=true}=_
  rw [witness_count]
  simp only [number_digits _ _ (legal _ _)]
  let e:Accepted S≃Models F:=Equiv.subtypeEquivRight (fun x=>sourceExpr_eval F x)
  exact Fintype.sum_equiv e _ _ (fun _=>rfl)

theorem binary_reduction (legal:∀i b,u i b<2^(w i)) :
    let t:=buildSource w u F
    let instance_:=data (inputs w) t.length (target w u F)
    file.parse (code w u F)=some (instance_,[]) ∧
    (code w u F).length≤bound (r+∑i,w i) (budget w F) (3*budget w F+1) ∧
    Nat.card {y:Fin instance_.1⊕Fin instance_.2.1→Bool // Holds instance_.2.2 y}=
      ∑x:Models F,∏i,u i (x.val i) := by
  let t:=buildSource w u F
  have hs:=nand_file (inputs w) t.body t.output
  dsimp only
  refine ⟨hs.1,hs.2.trans (bound_mono le_rfl (gates w u F) (by have:=gates w u F; dsimp only [t]; omega)),?_⟩
  exact (Nat.card_congr (CNFRenumber.models (target w u F) (gateNames (inputs w) t.length)).symm).trans (count w u F legal)

theorem native_index (v:(i:Fin r)×Fin (w i)) :
    ((inputs w (.inr v)):ℕ)=r+(∑i:Fin v.1,w (Fin.castLE v.1.isLt.le i))+v.2 := by
  change r+(finSigmaFinEquiv v:ℕ)=_
  rw [finSigmaFinEquiv_apply,Nat.add_assoc]

#print axioms binary_reduction
#print axioms native_index

end Paper7.SerializedWeights
