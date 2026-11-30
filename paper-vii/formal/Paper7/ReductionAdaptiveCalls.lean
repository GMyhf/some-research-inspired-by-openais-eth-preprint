import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic

/-! Actual adaptive call composition. A local action is one transition
of the chosen machine. Each oracle replacement supplies a genuine
finite transition trace from the caller's call state to its resume state.
Query construction, answer transport and decoding must occur in these
charged transitions. -/

namespace Paper7.ReductionCalls
variable {S Q A R : Type}

inductive Steps (step : S→S→Prop) : S→S→ℕ→Prop where
  | refl (s : S) : Steps step s s 0
  | next {s t u : S} {n : ℕ} : step s t→Steps step t u n→Steps step s u (n+1)

theorem Steps.append {step : S→S→Prop} {s t u : S} {m n : ℕ}
    (left : Steps step s t m) (right : Steps step t u n) : Steps step s u (m+n) := by
  induction left with
  | refl=>simpa only [Nat.zero_add] using right
  | next edge tail ih=>simpa only [Nat.add_right_comm] using Steps.next edge (ih right)

inductive Plan (S Q A R : Type) where
  | done (state : S) (result : R)
  | localStep (state : S) (next : Plan S Q A R)
  | call (state : S) (query : Q) (resume : A→Plan S Q A R)

def start : Plan S Q A R→S
  | .done s _ | .localStep s _ | .call s _ _=>s

def finish (answer : Q→A) : Plan S Q A R→S
  | .done s _=>s
  | .localStep _ next=>finish answer next
  | .call _ q resume=>finish answer (resume (answer q))

def result (answer : Q→A) : Plan S Q A R→R
  | .done _ r=>r
  | .localStep _ next=>result answer next
  | .call _ q resume=>result answer (resume (answer q))

def queries (answer : Q→A) : Plan S Q A R→List Q
  | .done _ _=>[]
  | .localStep _ next=>queries answer next
  | .call _ q resume=>q::queries answer (resume (answer q))

def localWork (answer : Q→A) : Plan S Q A R→ℕ
  | .done _ _=>0
  | .localStep _ next=>1+localWork answer next
  | .call _ q resume=>localWork answer (resume (answer q))

def Implemented (step : S→S→Prop) (answer : Q→A) (price : Q→ℕ) : Plan S Q A R→Prop
  | .done _ _=>True
  | .localStep s next=>step s (start next) ∧ Implemented step answer price next
  | .call s q resume=>
    (∃t,t≤price q ∧ Steps step s (start (resume (answer q))) t) ∧
      Implemented step answer price (resume (answer q))

theorem actual_sequence (step : S→S→Prop) (answer : Q→A) (price : Q→ℕ)
    (p : Plan S Q A R) (implementation : Implemented step answer price p) :
    ∃t,Steps step (start p) (finish answer p) t ∧
      t≤localWork answer p+((queries answer p).map price).sum := by
  induction p with
  | done s r=>exact ⟨0,Steps.refl s,by simp [localWork,queries]⟩
  | localStep s next ih=>
    obtain ⟨t,exec,bound⟩:=ih implementation.2
    refine ⟨t+1,Steps.next implementation.1 exec,?_⟩
    simp only [localWork,queries];omega
  | call s q resume ih=>
    obtain ⟨u,small,callExec⟩:=implementation.1
    obtain ⟨t,rest,bound⟩:=ih (answer q) implementation.2
    refine ⟨u+t,callExec.append rest,?_⟩
    simp only [localWork,queries,List.map_cons,List.sum_cons];omega

theorem answers_preserve (p : Plan S Q A R) (answer other : Q→A)
    (correct : ∀q∈queries answer p,other q=answer q) :
    result other p=result answer p ∧ finish other p=finish answer p ∧
      queries other p=queries answer p ∧ localWork other p=localWork answer p := by
  induction p with
  | done s r=>exact ⟨rfl,rfl,rfl,rfl⟩
  | localStep s next ih=>
    obtain ⟨a,b,c,d⟩:=ih correct
    exact ⟨a,b,c,congrArg (1+·) d⟩
  | call s q resume ih=>
    have head:other q=answer q:=correct q (by simp [queries])
    have tail:=ih (answer q) (fun x hx=>correct x (List.mem_cons_of_mem q hx))
    simpa only [result,finish,queries,localWork,head,List.cons.injEq,true_and] using tail

theorem bounded_sum (qs : List Q) (price : Q→ℕ) (B : ℕ) (bound : ∀q∈qs,price q≤B) :
    (qs.map price).sum≤qs.length*B := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have head:=bound q (List.mem_cons_self)
    have tail:=ih (fun x hx=>bound x (List.mem_cons_of_mem q hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem worst_query (step : S→S→Prop) (answer : Q→A) (price : Q→ℕ)
    (p : Plan S Q A R) (implementation : Implemented step answer price p)
    (B : ℕ) (bound : ∀q∈queries answer p,price q≤B) :
    ∃t,Steps step (start p) (finish answer p) t ∧
      t≤localWork answer p+(queries answer p).length*B := by
  obtain ⟨t,exec,small⟩:=actual_sequence step answer price p implementation
  exact ⟨t,exec,small.trans (Nat.add_le_add_left (bounded_sum _ _ B bound) _)⟩

#print axioms actual_sequence
#print axioms answers_preserve
#print axioms worst_query
end Paper7.ReductionCalls
