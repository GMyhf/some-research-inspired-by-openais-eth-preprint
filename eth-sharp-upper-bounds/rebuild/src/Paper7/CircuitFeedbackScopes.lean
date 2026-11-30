import Paper7.CircuitFeedbackReach
import Paper7.CircuitBlocksOriginalOwners

namespace Paper7.CircuitBlocks.Feedback
open SharedCircuit TruthCNF Placed Boundary
abbrev Graph (w g:ℕ):=Program (Gate (Fin w)) g
abbrev Cut (w g:ℕ):=Signal w g→Bool

def signals (w g:ℕ):List (Signal w g):=
  (List.finRange w).map Sum.inl ++ (List.finRange g).map Sum.inr

theorem listed (s:Signal w g):s∈signals w g:=by cases s <;> simp [signals]

theorem no_repeats (w g:ℕ):(signals w g).Nodup:=by
  rw [signals,List.nodup_append]
  exact ⟨(List.nodup_finRange w).map Sum.inl_injective,(List.nodup_finRange g).map Sum.inr_injective,
    by intro x hx y hy;rcases List.mem_map.mp hx with ⟨i,_,rfl⟩;rcases List.mem_map.mp hy with ⟨j,_,rfl⟩;simp⟩

def operands : Gate (Fin w) g→List (Signal w g)
  | .constant _=>[]
  | .input i=>[.inl i]
  | .binary _ a b=>[.inr a,.inr b]

theorem operand_iff (q:Gate (Fin w) g) (s:Signal w g):s∈operands q↔reads q s=true:=by
  cases q <;> cases s <;>simp [operands,reads] <;> grind

def scope (p:Graph w g) (j:Fin g):List (Signal w g):=.inr j::operands (record p j)

def adjacent (p:Graph w g) (X:Cut w g) (x y:Signal w g):Bool:=
  !X x && !X y && (List.finRange g).any (fun j=>(scope p j).any (fun t=>decide (t=x)) && (scope p j).any (fun t=>decide (t=y)))

theorem edges (p:Graph w g) (X:Cut w g) (x y:Signal w g):
    adjacent p X x y=true↔X x=false ∧ X y=false ∧ ∃j,x∈scope p j ∧ y∈scope p j:=by
  simp [adjacent,List.any_eq_true,and_assoc]

theorem edge_sym (p:Graph w g) (X:Cut w g) (a b:Signal w g) (h:adjacent p X a b=true):adjacent p X b a=true:=by
  obtain ⟨hx,hy,j,x,y⟩:=(edges ..).mp h
  exact (edges ..).mpr ⟨hy,hx,j,y,x⟩

def connected (p:Graph w g) (X:Cut w g):Signal w g→Signal w g→Bool:=
  floyd (adjacent p X) (signals w g).reverse

theorem connected_iff (p:Graph w g) (X:Cut w g) (a b:Signal w g):
    connected p X a b=true↔Relation.ReflTransGen (fun i j=>adjacent p X i j=true) a b:=
  complete _ _ (fun i=>List.mem_reverse.mpr (listed i))
theorem self (p:Graph w g) (X:Cut w g) (a:Signal w g):connected p X a a=true:=diagonal .. 
theorem flip (p:Graph w g) (X:Cut w g) {a b:Signal w g} (h:connected p X a b=true):connected p X b a=true:=
  symmetric_ _ (edge_sym p X) _ h
theorem join (p:Graph w g) (X:Cut w g) {a b c:Signal w g} (a_:connected p X a b=true) (b_:connected p X b c=true):connected p X a c=true:=
  closes _ _ b (List.mem_reverse.mpr (listed b)) a c a_ b_
theorem same_factor (p:Graph w g) (X:Cut w g) (j:Fin g) {a b:Signal w g}
    (ia:a∈scope p j) (ib:b∈scope p j) (xa:X a=false) (xb:X b=false):connected p X a b=true:=
  includes _ _ ((edges p X a b).mpr ⟨xa,xb,j,ia,ib⟩)

def label (p:Graph w g) (X:Cut w g) (a:Signal w g):Option (Signal w g):=(signals w g).find? (connected p X a)

theorem label_exists (p:Graph w g) (X:Cut w g) (a:Signal w g):∃j,label p X a=some j:=by
  cases h:label p X a with
  | some j=>exact ⟨j,rfl⟩
  | none=>exact ((List.find?_eq_none.mp h) a (listed a) (self p X a)).elim

theorem label_iff (p:Graph w g) (X:Cut w g) (a b:Signal w g):
    label p X a=label p X b↔connected p X a b=true:=by
  constructor
  · intro same;obtain ⟨j,ja⟩:=label_exists p X a
    exact join p X (List.find?_some ja) (flip p X (List.find?_some (same ▸ ja : label p X b=some j)))
  · intro ab
    have eq:connected p X a=connected p X b:=by
      funext c;apply Bool.eq_iff_iff.mpr
      exact ⟨join p X (flip p X ab),join p X ab⟩
    simp only [label,eq]

end Paper7.CircuitBlocks.Feedback
#print axioms Paper7.CircuitBlocks.Feedback.connected_iff
#print axioms Paper7.CircuitBlocks.Feedback.label_iff

