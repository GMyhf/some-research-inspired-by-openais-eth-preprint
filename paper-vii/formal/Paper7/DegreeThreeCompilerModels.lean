import Paper7.DegreeThreeCompilerRequests
import Paper7.DegreeThreeConstraintModels

/-! Source models correspond to every named tour in the actual graph
printed by the ordinary source-table compiler. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Compiler
open Equiv
open scoped Classical

theorem left_signal (p:Input) (i:Fin (count p)):
    (Initial.indexed p.n p.m).signal (request p i).val.1=Base.variableSignal (owner p i):=by
  change Base.signal ((Initial.labelIds p.n p.m).symm
    (Initial.labelIds p.n p.m (.inl (owner p i))))= _
  rw [symm_apply_apply]
  rfl

theorem right_signal (p:Input) (i:Fin (count p)):
    (Initial.indexed p.n p.m).signal (request p i).val.2=
      Base.clauseSignal (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2:=by
  change Base.signal ((Initial.labelIds p.n p.m).symm
    (Initial.labelIds p.n p.m (.inr (finProdFinEquiv.symm i))))= _
  rw [symm_apply_apply]
  rfl

theorem request_semantics (p:Input) (x:Fin p.n→Bool) (choice:Fin p.m→Fin 3) (i:Fin (count p)):
    (Initial.indexed p.n p.m).Constraint (request p i) (Base.generate x choice) ↔
      (x (owner p i)=true ↔ choice (finProdFinEquiv.symm i).1=(finProdFinEquiv.symm i).2):=by
  unfold Wired.Constraint XorGraph.Exclusive
  rw [left_signal,right_signal,Base.variable_signal,Base.clause_signal]
  tauto

theorem indexed_accepts (p:Input) (x:Fin p.n→Bool) (choice:Fin p.m→Fin 3):
    (Initial.indexed p.n p.m).Accepts (List.ofFn (request p)) (Base.generate x choice) ↔
      p.T.Compatible x choice:=by
  change (∀q∈List.ofFn (request p),_) ↔ _
  rw [List.forall_mem_ofFn_iff]
  constructor
  · intro h c j
    have yes:=(request_semantics p x choice (finProdFinEquiv (c,j))).mp (h _)
    simpa only [owner,Equiv.symm_apply_apply] using yes
  · intro h i
    exact (request_semantics p x choice i).mpr (h _ _)

def indexedModels (p:Input):p.T.Models≃(Initial.indexed p.n p.m).Solutions (List.ofFn (request p)):=
  p.T.choicesEquiv.trans (Equiv.subtypeEquiv Base.tourEquiv (fun z=>(indexed_accepts p z.1 z.2).symm))

def physicalModels (p:Input):p.T.Models≃((initial p).G.wired (initial p).sound).Solutions (initial p).pending:=
  (indexedModels p).trans ((Initial.represents p.n p.m).solutions (List.ofFn (request p)))

def tours (p:Input):p.T.Models≃(target p).graph.Tour:=
  (physicalModels p).trans ((initial p).G.sequenceEquiv (initial p).sound (initial p).pending)

theorem counted (p:Input):Nat.card p.T.Models=Nat.card (target p).graph.Tour:=Nat.card_congr (tours p)

end Paper7.DegreeThreeHamiltonian.Compiler
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.tours
