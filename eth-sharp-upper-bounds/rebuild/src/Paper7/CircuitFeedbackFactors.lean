import Paper7.CircuitFeedbackScopes
import Paper7.CircuitBlocksContraction

namespace Paper7.CircuitBlocks.Feedback
open SharedCircuit TruthCNF Placed Boundary
open scoped BigOperators

def gateLabel (p:Graph w g) (X:Cut w g) (j:Fin g):Option (Signal w g):=
  ((scope p j).find? (fun a=> !X a)).bind (label p X)

theorem gate_label (p:Graph w g) (X:Cut w g) (j:Fin g) (s:Signal w g) (in_:s∈scope p j) (outside:X s=false):
    gateLabel p X j=label p X s:=by
  unfold gateLabel
  cases h:(scope p j).find? (fun a=> !X a) with
  | none=>exact ((List.find?_eq_none.mp h) s in_ (by simp [outside])).elim
  | some x=>
    change label p X x=label p X s
    exact (label_iff ..).mpr (same_factor p X j (List.mem_of_find?_eq_some h) in_ (by simpa only [Bool.not_eq_true'] using List.find?_some h) outside)

def splitGraph (p:Graph w g) (X:Cut w g):Placement (Fin w) (Option (Signal w g)) g:=
  ⟨fun i=>label p X (.inl i),gateLabel p X,fun i=>X (.inl i),fun j=>X (.inr j)⟩

theorem gate_self (p:Graph w g) (X:Cut w g) (i:Fin g) (hx:X (.inr i)=false):gateLabel p X i=label p X (.inr i):=
  gate_label p X i _ (List.mem_cons_self ..) hx

theorem operand_gate (p:Graph w g) (X:Cut w g) (j i:Fin g) (mem_ : Sum.inr i∈operands (record p j)):
    gateLabel p X i=gateLabel p X j ∨ X (.inr i)=true:=by
  cases e:X (.inr i) with
  | true=>exact Or.inr rfl
  | false=>exact Or.inl ((gate_self p X i e).trans (gate_label p X j (.inr i) (List.mem_cons_of_mem _ mem_) e).symm)

theorem legal_split (p:Graph w g) (X:Cut w g):(splitGraph p X).Legal p:=by
  intro j
  cases r:record p j with
  | constant _=>trivial
  | input i=>
    cases e:X (.inl i) with
    | true=>exact Or.inr e
    | false=>exact Or.inl (gate_label p X j (.inl i) (by simp [scope,r,operands]) e).symm
  | binary op a b=>
    exact ⟨operand_gate p X j a (by simp [r,operands]),operand_gate p X j b (by simp [r,operands])⟩

/-- The gate relation with a cut output is checked at its home block, which
is selected using all the remaining operands in its factor. -/
theorem branch_count (p:Graph w g) (o:Fin g) (X:Cut w g):
    (∑a:(splitGraph p X).Port→Bool,∏b,(splitGraph p X).entry p o a b)=
    Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}:=
  (splitGraph p X).contraction p o (legal_split p X)

def swapCut (p:Graph w g) (X:Cut w g):
    (splitGraph p X).Port ≃ {s:Signal w g // X s=true} where
  toFun
    | .inl i=>⟨.inl i.val,i.property⟩
    | .inr j=>⟨.inr j.val,j.property⟩
  invFun
    | ⟨.inl i,h⟩=>.inl ⟨i,h⟩
    | ⟨.inr j,h⟩=>.inr ⟨j,h⟩
  left_inv x:=by cases x <;>rfl
  right_inv x:=by rcases x with ⟨i|j,h⟩ <;>rfl

theorem branches (p:Graph w g) (X:Cut w g):Fintype.card ((splitGraph p X).Port→Bool)=2^Fintype.card {s:Signal w g // X s=true}:=by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_congr (swapCut p X)]

def freeList (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)):List (Fin w):=
  (List.finRange w).filter (fun i=> !X (.inl i) && decide (label p X (.inl i)=b))

theorem free_mem (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (i:Fin w):
    i∈freeList p X b ↔ X (.inl i)=false ∧ label p X (.inl i)=b:=by simp [freeList]

theorem free_size (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)):
    Fintype.card ((splitGraph p X).Priv b)=(freeList p X b).length:=by
  have set_:(freeList p X b).toFinset=Finset.univ.filter (fun i:Fin w=>X (.inl i)=false ∧ label p X (.inl i)=b):=by
    ext i;simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and,free_mem]
  have nd:(freeList p X b).Nodup:=(List.nodup_finRange w).filter _
  rw [Fintype.card_subtype,←List.toFinset_card_of_nodup nd,set_]
  rfl

theorem actual_entries (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)):
    Fintype.card ((splitGraph p X).Priv b→Bool)=2^(freeList p X b).length:=by
  rw [Fintype.card_fun,Fintype.card_bool,free_size]

end Paper7.CircuitBlocks.Feedback
#print axioms Paper7.CircuitBlocks.Feedback.legal_split
#print axioms Paper7.CircuitBlocks.Feedback.branch_count
#print axioms Paper7.CircuitBlocks.Feedback.actual_entries

