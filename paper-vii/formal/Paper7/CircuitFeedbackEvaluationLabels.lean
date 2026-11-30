import Paper7.CircuitFeedbackEvaluationOrder
import Mathlib.Data.List.FinRange

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Matrix
theorem sorted (w g:ℕ):(signals w g).Pairwise (fun a b=>addr a<addr b):=by
  rw [signals,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨List.pairwise_lt_finRange w,(List.pairwise_lt_finRange g).imp (fun {i j} h=>Nat.add_lt_add_left h w),?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
  change i.val<w+j.val;have:=i.isLt;omega

theorem minimum (p:Graph w g) (X:Cut w g) (s b:Signal w g) (got:label p X s=some b):
    ∀q:Signal w g,addr q<addr b→connected p X s q=false:=by
  obtain ⟨_,pre,tail,eq,no_⟩:=List.find?_eq_some_iff_append.mp got
  have order:=sorted w g;rw [eq,List.pairwise_append] at order
  have after_:∀q∈tail,addr b<addr q:=(List.pairwise_cons.mp order.2.1).1
  intro q smaller;have occurs:=listed q;rw [eq,List.mem_append,List.mem_cons] at occurs
  rcases occurs with in_ | same | later
  · simpa only [Bool.not_eq_true'] using no_ q in_
  · exact (Nat.lt_irrefl _ (same ▸ smaller)).elim
  · exact (Nat.lt_asymm smaller (after_ q later)).elim

theorem label_test (p:Graph w g) (X:Cut w g) (s b:Signal w g):label p X s=some b ↔
    connected p X s b=true ∧ ∀q:Signal w g,addr q<addr b→connected p X s q=false:=by
  constructor
  · intro found;exact ⟨List.find?_some found,minimum p X s b found⟩
  · rintro ⟨yes,min_⟩;obtain ⟨q,found⟩:=label_exists p X s
    have eq:addr q=addr b:=by
      by_contra ne;rcases lt_or_gt_of_ne ne with low | high
      · exact Bool.noConfusion ((min_ q low).symm.trans (List.find?_some found))
      · exact Bool.noConfusion ((minimum p X s q found b high).symm.trans yes)
    exact found.trans (congrArg some ((address_inj ..).mp eq))

theorem gate_some (p:Graph w g) (X:Cut w g) (j:Fin g) (b:Signal w g):gateLabel p X j=some b ↔
    ∃s∈scope p j,X s=false ∧ label p X s=some b:=by
  constructor
  · intro eq;cases hit:(scope p j).find? (fun t=> !X t) with
    | none=>simp [gateLabel,hit] at eq
    | some s=>
      exact ⟨s,List.mem_of_find?_eq_some hit,by simpa only [Bool.not_eq_true'] using List.find?_some hit,by simpa only [gateLabel,hit,Option.bind_some] using eq⟩
  · rintro ⟨s,member,uncut,eq⟩;exact (gate_label p X j s member uncut).trans eq

theorem gate_none (p:Graph w g) (X:Cut w g) (j:Fin g):gateLabel p X j=none ↔ ∀s∈scope p j,X s=true:=by
  constructor
  · intro eq s inside;cases hi:X s with
    | true=>rfl
    | false=>obtain ⟨b,found⟩:=label_exists p X s;have both:some b=none:=((gate_some ..).mpr ⟨s,inside,hi,found⟩).symm.trans eq;contradiction
  · intro all_;have missing:(scope p j).find? (fun t=> !X t)=none:=List.find?_eq_none.mpr (fun s hs=>by simp [all_ s hs]);simp [gateLabel,missing]

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.label_test
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.gate_some
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.gate_none

