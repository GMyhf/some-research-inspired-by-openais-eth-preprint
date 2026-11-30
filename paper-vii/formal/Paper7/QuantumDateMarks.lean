import Paper7.QuantumSuccessorEndpoints
import Paper7.QuantumIncidenceSourceFile

/-! Decode the actual chronological mark bank into original gate
events. A skipped interval has no touched wire precisely when all its
physically sampled dates and both endpoint flags are zero. -/
namespace Paper7.QuantumEndpointFile
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumIncidenceBank
def active (gs:List (Gate n)) (t:ℕ) (i:Fin n):Prop:=∃s:Bool,mark gs t s i.val=true
theorem mark_some (gs:List (Gate n)) (t:ℕ) (g:Gate n) (s:Bool) (i:Fin n) (ev:gs[t]?=some g):
    mark gs t s i.val=touched g s i.val:=by
  obtain ⟨ht,eq⟩:=List.getElem?_eq_some_iff.mp ev;rw [mark,dif_pos ht,eq]
theorem at_event (p q:List (Gate n)) (g:Gate n) (s:Bool) (i:Fin n):
    mark (p++g::q) p.length s i.val=touched g s i.val:=by
  apply mark_some;rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
theorem interior (p q v:List (Gate n)) (j:Fin q.length) (s:Bool) (i:Fin n):
    mark (p++q++v) (p.length+j.val) s i.val=touched q[j.val] s i.val:=by
  exact mark_some _ _ _ _ _ (slice p q v j)
theorem support_iff (gs:List (Gate n)) (i:Fin n):
    i∈support gs ↔ ∃j:Fin gs.length,∃s:Bool,touched gs[j.val] s i.val=true:=by
  induction gs with
  | nil=>simp [support]
  | cons g gs ih=>
    have sides: (∃s:Bool,touched g s i.val=true) ↔ match g with
      | .single ..=>False | .double a b _ _=>i=a ∨ i=b:=by
      cases g with
      | single=>simp [touched]
      | double a b h d=>simp only [Bool.exists_bool,touched,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,Fin.val_inj]
    have split_:(∃j:Fin (g::gs).length,∃s:Bool,touched (g::gs)[j.val] s i.val=true) ↔
        (∃s,touched g s i.val=true) ∨ ∃j:Fin gs.length,∃s:Bool,touched gs[j.val] s i.val=true:=by
      constructor
      · rintro ⟨⟨j,h⟩,s,ok⟩;cases j with
        | zero=>exact Or.inl ⟨s,ok⟩
        | succ j=>exact Or.inr ⟨⟨j,Nat.lt_of_succ_lt_succ h⟩,s,ok⟩
      · rintro (⟨s,ok⟩|⟨j,s,ok⟩)
        · exact ⟨⟨0,Nat.succ_pos _⟩,s,ok⟩
        · exact ⟨j.succ,s,ok⟩
    rw [split_,sides,←ih];cases g <;>simp [support,or_assoc]
theorem quiet_dates (p q v:List (Gate n)) (i:Fin n):
    i∉support q ↔ ∀t,p.length≤t→t<p.length+q.length→¬active (p++q++v) t i:=by
  rw [support_iff];constructor
  · intro no t lo hi yes
    let j:Fin q.length:=⟨t-p.length,by omega⟩
    obtain ⟨s,m⟩:=yes
    refine no ⟨j,s,?_⟩
    rw [←interior p q v j s i];rwa [show p.length+j.val=t by dsimp only [j];omega]
  · rintro no ⟨j,s,h⟩
    exact no (p.length+j.val) (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _) ⟨s,(interior p q v j s i).trans h⟩
#print axioms quiet_dates
end Paper7.QuantumEndpointFile
