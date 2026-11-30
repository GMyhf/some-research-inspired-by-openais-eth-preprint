import Paper7.CircuitBlocksIncident
import Mathlib.Data.List.FinRange

namespace Paper7.CircuitBlocks.Boundary
open SharedCircuit TruthCNF Placed

structure Owners (w g B : ℕ) where
  primary : Fin w→Fin B
  gate : Fin g→Fin B

abbrev Signal (w g : ℕ):=Fin w⊕Fin g
def producer (O : Owners w g B):Signal w g→Fin B:=Sum.elim O.primary O.gate
def reads (a : Gate (Fin w) g) (s : Signal w g):Bool:=match a,s with
  | .input i,.inl j=>decide (i=j)
  | .binary _ u v,.inr j=>decide (u=j ∨ v=j)
  | _,_=>false

def consumer (O : Owners w g B) (p : Program (Gate (Fin w)) g) (s : Signal w g) (b : Fin B):Bool:=
  decide (producer O s≠b) && (List.finRange g).any (fun j=>decide (O.gate j=b) && reads (record p j) s)
def exported (O : Owners w g B) (p : Program (Gate (Fin w)) g) (s : Signal w g):Bool:=
  (List.finRange B).any (consumer O p s)
def placement (O : Owners w g B) (p : Program (Gate (Fin w)) g):Placement (Fin w) (Fin B) g:=
  ⟨O.primary,O.gate,fun i=>exported O p (.inl i),fun i=>exported O p (.inr i)⟩

theorem consuming (O : Owners w g B) (p : Program (Gate (Fin w)) g) (s : Signal w g) (b : Fin B):
    consumer O p s b=true↔producer O s≠b ∧ ∃j,O.gate j=b ∧ reads (record p j) s=true:=by
  simp [consumer,List.any_eq_true]
theorem exports (O : Owners w g B) (p : Program (Gate (Fin w)) g) (s : Signal w g):
    exported O p s=true↔∃b,consumer O p s b=true:=by simp [exported,List.any_eq_true]
theorem crossing (O : Owners w g B) (p : Program (Gate (Fin w)) g) (s : Signal w g) (j : Fin g) (read_:reads (record p j) s=true):
    producer O s=O.gate j ∨ exported O p s=true:=by
  by_cases eq:producer O s=O.gate j
  · exact Or.inl eq
  · exact Or.inr ((exports ..).mpr ⟨O.gate j,(consuming ..).mpr ⟨eq,j,rfl,read_⟩⟩)
theorem legal (O : Owners w g B) (p : Program (Gate (Fin w)) g):(placement O p).Legal p:=by
  intro j;cases eq:record p j with
  | constant _=>trivial
  | input i=>exact crossing O p (.inl i) j (by simp [eq,reads])
  | binary op u v=>exact ⟨crossing O p (.inr u) j (by simp [eq,reads]),crossing O p (.inr v) j (by simp [eq,reads])⟩

def signal (O : Owners w g B) (p : Program (Gate (Fin w)) g): (placement O p).Port→Signal w g
  | .inl i=>.inl i.val
  | .inr j=>.inr j.val
def attached (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port) (b : Fin B):Bool:=
  decide (producer O (signal O p q)=b) || consumer O p (signal O p q) b

theorem touches (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port) (b : Fin B):
    attached O p q b=true↔(placement O p).Touches p b q:=by
  rw [attached,Bool.or_eq_true,decide_eq_true_eq,consuming]
  by_cases own:producer O (signal O p q)=b
  · refine ⟨fun _=>?_,fun _=>Or.inl own⟩;cases q with
    | inl i=>exact Or.inl own
    | inr j=>exact Or.inl own
  · simp only [own,false_or,ne_eq,not_false_eq_true,true_and]
    cases q with
    | inl i=>
      change (∃j,O.gate j=b ∧ reads (record p j) (.inl i.val)=true)↔O.primary i.val=b ∨ ∃j,O.gate j=b ∧ record p j=.input i.val
      constructor
      · rintro ⟨j,at_,h⟩;refine Or.inr ⟨j,at_,?_⟩
        cases e:record p j <;>simp [reads,e] at h;simp [h]
      · rintro (eq|⟨j,at_,h⟩)
        · exact (own eq).elim
        · exact ⟨j,at_,by simp [h,reads]⟩
    | inr i=>
      change (∃j,O.gate j=b ∧ reads (record p j) (.inr i.val)=true)↔O.gate i.val=b ∨ ∃j op u v,O.gate j=b ∧ record p j=.binary op u v ∧ (u=i.val ∨ v=i.val)
      constructor
      · rintro ⟨j,at_,h⟩;apply Or.inr
        cases e:record p j with
        | constant _=>simp [reads,e] at h
        | input _=>simp [reads,e] at h
        | binary op u v=>exact ⟨j,op,u,v,at_,e,by simpa [reads,e] using h⟩
      · rintro (eq|⟨j,op,u,v,at_,e,one⟩)
        · exact (own eq).elim
        · exact ⟨j,at_,by simpa [reads,e] using one⟩

def roster (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):List (Fin B):=
  (List.finRange B).filter (attached O p q)
theorem roster_exact (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):
    (roster O p q).Nodup ∧ ∀b,b∈roster O p q↔(placement O p).Touches p b q:=by
  refine ⟨(List.nodup_finRange B).filter _,?_⟩;intro b
  simp only [roster,List.mem_filter,List.mem_finRange,true_and,touches]
theorem owns (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):
    producer O (signal O p q)∈roster O p q:=by
  unfold roster;rw [List.mem_filter];exact ⟨List.mem_finRange _,by simp [attached]⟩
theorem receives (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):
    ∃b,b∈roster O p q ∧ b≠producer O (signal O p q):=by
  have h:exported O p (signal O p q)=true:=by cases q with | inl i=>exact i.property | inr j=>exact j.property
  obtain ⟨b,v⟩:=(exports ..).mp h
  exact ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [attached,v]⟩,Ne.symm ((consuming ..).mp v).1⟩

end Paper7.CircuitBlocks.Boundary
#print axioms Paper7.CircuitBlocks.Boundary.legal
#print axioms Paper7.CircuitBlocks.Boundary.roster_exact

