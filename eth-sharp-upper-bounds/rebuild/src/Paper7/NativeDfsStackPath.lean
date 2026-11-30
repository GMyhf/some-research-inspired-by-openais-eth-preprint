import Paper7.NativeDfsStackMachine
/-! A postorder evaluation has a uniquely specified stream of actual
stack messages. Every intermediate transition starts with the
continue bit, and only the final root result has the stop bit set. -/
namespace Paper7.NativeDfsControl.StackFile
open Files

def wordAt:List Response→Word→ℕ→Word
  | [],last,_=>last
  | r::_,_,0=>current r.caller r.prior
  | _::rs,last,j+1=>wordAt rs last j

theorem first_word {takes:Word→Event→Prop} {a b:Word} {rs:List Response} (path:Path takes a rs b):wordAt rs b 0=a:=by
  cases path <;>rfl

theorem last_word (rs:List Response) (last:Word):wordAt rs last rs.length=last:=by
  induction rs with
  | nil=>rfl
  | cons _ _ ih=>exact ih

theorem rowAt {takes:Word→Event→Prop} {a b:Word} {rs:List Response} (path:Path takes a rs b) (j:ℕ) (hj:j<rs.length):
    ∃r∈rs,takes r.caller r.event ∧ wordAt rs b j=current r.caller r.prior ∧ wordAt rs b (j+1)=r.out:=by
  induction path generalizing j with
  | empty=>exact False.elim (Nat.not_lt_zero j hj)
  | step r h p ih=>
    cases j with
    | zero=>exact ⟨r,List.mem_cons_self,h,rfl,first_word p⟩
    | succ i=>
      obtain ⟨s,mem,local_,src,dst⟩:=ih i (Nat.lt_of_succ_lt_succ hj)
      exact ⟨s,List.mem_cons_of_mem _ mem,local_,src,dst⟩

def payloadAt (rs:List Response) (y:Word) (j:ℕ):Word:=(wordAt rs (true::y) j).tail

theorem tagged {takes:Word→Event→Prop} {c y:Word} {rs:List Response} (p:Path takes c rs (true::y)) (j:ℕ) (hj:j≤rs.length):
    wordAt rs (true::y) j=decide (j=rs.length)::payloadAt rs y j:=by
  rcases lt_or_eq_of_le hj with h|rfl
  · obtain ⟨r,_,_,src,_⟩:=rowAt p j h
    rw [payloadAt,src,decide_eq_false (Nat.ne_of_lt h)];rfl
  · rw [payloadAt,last_word,decide_eq_true rfl];rfl

theorem max_payload {takes:Word→Event→Prop} {c y:Word} {rs:List Response} (p:Path takes c rs (true::y)) (j M:ℕ) (hj:j≤rs.length)
    (last:y.length≤M) (bounded_:∀r∈rs,(current r.caller r.prior).length≤M):(payloadAt rs y j).length≤M:=by
  rcases lt_or_eq_of_le hj with h|rfl
  · obtain ⟨r,mem,_,src,_⟩:=rowAt p j h
    unfold payloadAt;rw [src]
    exact (Nat.le_succ _).trans (bounded_ r mem)
  · unfold payloadAt;rw [last_word];exact last
end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.tagged
