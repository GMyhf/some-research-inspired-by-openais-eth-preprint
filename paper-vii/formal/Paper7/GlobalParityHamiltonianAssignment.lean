import Paper7.GlobalParityHamiltonianLanes

/-! A tour itself determines each variable sign. An entire clause
connector forces a true occurrence, including the empty-clause case. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h)
def laneChoice (f:Perm (Vertex n m h)) (v:Fin n):Bool:=match f (variablePort v) with
  | .inl _=>false | .inr (p,_)=>T.sign p
def assignment (f:Perm (Vertex n m h)) (v:Fin n):Bool:=!T.laneChoice f v
variable (f:Perm (Vertex n m h)) (cycle:f.IsCycleOn Set.univ) (edges:∀x,T.arc x (f x))
include edges in
theorem picked (v:Fin n):∃p:Fin h,T.owner p=v ∧ T.first_ p ∧ f (variablePort v)=port p 0 ∧ T.laneChoice f v=T.sign p:=by
  have E:=edges (variablePort v)
  rcases eq:f (variablePort v) with i|⟨p,d⟩
  · rw [eq] at E;change n+m ≤ v.val ∧ _ at E;have:=v.isLt;omega
  · rw [eq] at E;change (d=0 ∧ v.val=(T.owner p).val ∧ _) ∨ (d=2 ∧ v.val=n+(T.row p).val) at E
    rcases E with ⟨rfl,loc,first⟩|⟨_,bad⟩
    · refine ⟨p,Fin.ext loc.symm,first,rfl,?_⟩;rw [laneChoice,eq]
    · have:=v.isLt;omega
include cycle edges in
theorem source_orientation (p:Fin h):orientation f p=true ↔ T.laneChoice f (T.owner p)=T.sign p:=by
  have all_ (k:ℕ):∀p:Fin h,p.val=k → (orientation f p=true ↔ T.laneChoice f (T.owner p)=T.sign p):=by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro e ek
      rcases T.prior e with first|⟨q,next⟩
      · obtain ⟨u,who,fu,start,chosen⟩:=T.picked f edges (T.owner e)
        rw [T.first_forward f cycle edges first]
        constructor
        · intro begin_;have same:=start.symm.trans begin_
          have same_:u=e:=by simpa only [port,Sum.inr.injEq,Prod.mk.injEq,and_true] using same
          rw [chosen,same_]
        · intro sign
          have l:T.lane e u:=⟨who.symm,sign.symm.trans chosen⟩
          rw [T.first_unique l first fu];rw [who];exact start
      · have prev:=ih q.val ((show q.val<e.val from next.2.1).trans_eq ek) q rfl
        rw [←T.next_forward f cycle edges next,prev,next.1.1,next.1.2]
  exact all_ p.val p rfl
include cycle edges in
theorem clause_satisfied (c:Fin m):∃p:Fin h,T.row p=c ∧ T.assignment f (T.owner p)=T.sign p:=by
  have E:=edges (clausePort c)
  rcases eq:f (clausePort c) with i|⟨p,d⟩
  · rw [eq] at E;change n+m ≤ n+c.val ∧ _ at E;have:=c.isLt;omega
  · rw [eq] at E;change (d=0 ∧ n+c.val=(T.owner p).val ∧ _) ∨ (d=2 ∧ n+c.val=n+(T.row p).val) at E
    rcases E with ⟨_,bad,_⟩|⟨rfl,loc⟩
    · have:=(T.owner p).isLt;omega
    · have off:orientation f p≠true:=by
        intro yes;have front:=T.forward f cycle edges yes
        have bad:=f.injective (eq.trans front.2.symm);simp [clausePort,mark,port] at bad
      have neq:=mt (T.source_orientation f cycle edges p).mpr off
      refine ⟨p,Fin.ext (by omega),?_⟩
      unfold assignment;cases a:T.laneChoice f (T.owner p) <;>cases b:T.sign p <;>simp_all
#print axioms source_orientation
#print axioms clause_satisfied
end Paper7.GlobalParityHamiltonianGraph.Table

