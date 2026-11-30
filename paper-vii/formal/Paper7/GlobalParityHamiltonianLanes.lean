import Paper7.GlobalParityHamiltonianKeys

/-! The orientation of the first occurrence of a variable lane is read
at its connector. Consecutive occurrences have the identical direction. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h)
def variablePort (v:Fin n):Vertex n m h:=mark ⟨v.val,by have:=v.isLt;omega⟩
def clausePort (v:Fin m):Vertex n m h:=mark ⟨n+v.val,by have:=v.isLt;omega⟩
theorem lane_refl (p:Fin h):T.lane p p:=⟨rfl,rfl⟩
theorem lane_symm {p q:Fin h} (pq:T.lane p q):T.lane q p:=⟨pq.1.symm,pq.2.symm⟩
theorem lane_trans {p q u:Fin h} (pq:T.lane p q) (qu:T.lane q u):T.lane p u:=⟨pq.1.trans qu.1,pq.2.trans qu.2⟩
theorem next_right {p q r:Fin h} (pq:T.next_ p q) (pr:T.next_ p r):q=r:=le_antisymm (pq.2.2 r pr.1 pr.2.1) (pr.2.2 q pq.1 pq.2.1)
theorem next_left {p q r:Fin h} (pq:T.next_ p q) (rq:T.next_ r q):p=r:=by
  have pr:=T.lane_trans pq.1 (T.lane_symm rq.1)
  rcases lt_trichotomy p r with l|e|g
  · exact False.elim (rq.2.1.not_ge (pq.2.2 r pr l))
  · exact e
  · exact False.elim (pq.2.1.not_ge (rq.2.2 p (T.lane_symm pr) g))
theorem first_unique {p q:Fin h} (l:T.lane p q) (a:T.first_ p) (b:T.first_ q):p=q:=le_antisymm (a q l) (b p (T.lane_symm l))
theorem prior (q:Fin h):(T.first_ q) ∨ ∃p,T.next_ p q:=by
  classical
  by_cases first:T.first_ q
  · exact .inl first
  · right;unfold first_ at first;push_neg at first
    obtain ⟨u,same,less⟩:=first
    let B:=Finset.univ.filter (fun p:Fin h=>T.lane q p ∧ p<q)
    have in_ (p:Fin h):p∈B ↔ T.lane q p ∧ p<q:=by simp [B]
    have ne:B.Nonempty:=⟨u,(in_ u).mpr ⟨same,less⟩⟩
    let p:=B.max' ne;obtain ⟨qp,ord⟩:=(in_ p).mp (B.max'_mem ne)
    refine ⟨p,T.lane_symm qp,ord,?_⟩;intro v pv lt
    by_contra! before
    exact lt.not_ge (B.le_max' _ ((in_ v).mpr ⟨T.lane_trans qp pv,before⟩))
variable (f:Perm (Vertex n m h)) (cycle:f.IsCycleOn Set.univ) (edges:∀x,T.arc x (f x))
include cycle edges
theorem forward {p:Fin h} (yes:orientation f p=true):f (port p 0)=port p 1 ∧ f (port p 1)=port p 2:=by
  simpa only [yes,if_true] using T.oriented f cycle edges p
theorem backward {p:Fin h} (no:orientation f p=false):f (port p 2)=port p 1 ∧ f (port p 1)=port p 0:=by
  simpa only [no,Bool.false_eq_true,if_false] using T.oriented f cycle edges p
theorem first_forward {p:Fin h} (first:T.first_ p):
    orientation f p=true ↔ f (variablePort (T.owner p))=port p 0:=by
  constructor
  · intro front
    have joints:=T.forward f cycle edges front
    let a:=port (n:=n) (m:=m) p 0
    let y:=f.symm a;have to_:f y=a:=f.apply_symm_apply a
    have edge:=edges y;rw [to_] at edge
    suffices eq:y=variablePort (T.owner p) by rw [←eq];exact to_
    rcases e:y with i|⟨q,d⟩
    · rw [e] at edge;change (_=0 ∧ _ ∧ _) ∨ ((0:Fin 3)=2 ∧ _) at edge
      rcases edge with ⟨_,who,_⟩|⟨bad,_⟩
      · exact congrArg Sum.inl (Fin.ext who)
      · exact False.elim ((by decide:(0:Fin 3)≠2) bad)
    · rw [e] at edge;change (q=p ∧ (d.val+1=0 ∨ 0+1=d.val)) ∨ (d=2 ∧ (0:Fin 3)=0 ∧ T.next_ q p) ∨ (d=0 ∧ (0:Fin 3)=2 ∧ _) at edge
      rcases edge with ⟨rfl,dif⟩|⟨_,_,before⟩|⟨_,bad,_⟩
      · have j:d=1:=Fin.ext (by omega)
        have both:f (port q 1)=port q 0:=by rw [←j];rw [e] at to_;exact to_
        have impossible:port (n:=n) (m:=m) q 2=port q 0:=joints.2.symm.trans both
        simp [port] at impossible
      · exact False.elim (before.2.1.not_ge (first q (T.lane_symm before.1)))
      · exact False.elim ((by decide:(0:Fin 3)≠2) bad)
  · intro begin_;cases o:orientation f p with
    | true=>rfl
    | false=>
      have j:=T.backward f cycle edges o
      have bad:=f.injective (begin_.trans j.2.symm);simp [variablePort,mark,port] at bad

theorem next_forward {p q:Fin h} (pq:T.next_ p q):orientation f p=true ↔ orientation f q=true:=by
  constructor
  · intro left;have joints:=T.forward f cycle edges left
    have edge:=edges (port p 2)
    have eq:f (port p 2)=port q 0:=by
      rcases e:f (port p 2) with i|⟨r,d⟩
      · rw [e] at edge;change ((2:Fin 3)=2 ∧ _ ∧ _) ∨ ((2:Fin 3)=0 ∧ _) at edge
        rcases edge with ⟨_,_,last_⟩|⟨bad,_⟩
        · exact False.elim (pq.2.1.not_ge (last_ q pq.1))
        · exact False.elim ((by decide:(2:Fin 3)≠0) bad)
      · rw [e] at edge;change (p=r ∧ (2+1=d.val ∨ d.val+1=2)) ∨ ((2:Fin 3)=2 ∧ d=0 ∧ T.next_ p r) ∨ ((2:Fin 3)=0 ∧ _) at edge
        rcases edge with ⟨rfl,diff⟩|⟨_,rfl,next_⟩|⟨bad,_⟩
        · have d1:d=1:=Fin.ext (by have:=d.isLt;omega)
          have same:f (port p 2)=port p 1:=by rw [←d1];exact e
          have impossible:=f.injective (same.trans joints.1.symm);simp [port] at impossible
        · rw [T.next_right pq next_];rfl
        · exact False.elim ((by decide:(2:Fin 3)≠0) bad)
    cases o:orientation f q with
    | true=>rfl
    | false=>
      have rev:=T.backward f cycle edges o
      have bad:=f.injective (eq.trans rev.2.symm);simp [port] at bad
  · intro right;have joints:=T.forward f cycle edges right
    let dest:=port (n:=n) (m:=m) q 0;let y:=f.symm dest;have to_:f y=dest:=f.apply_symm_apply _
    have edge:=edges y;rw [to_] at edge
    have prev:y=port p 2:=by
      rcases e:y with i|⟨r,d⟩
      · rw [e] at edge;change ((0:Fin 3)=0 ∧ _ ∧ _) ∨ ((0:Fin 3)=2 ∧ _) at edge
        rcases edge with ⟨_,_,first⟩|⟨bad,_⟩
        · exact False.elim (pq.2.1.not_ge (first p (T.lane_symm pq.1)))
        · exact False.elim ((by decide:(0:Fin 3)≠2) bad)
      · rw [e] at edge;change (r=q ∧ (d.val+1=0 ∨ 0+1=d.val)) ∨ (d=2 ∧ (0:Fin 3)=0 ∧ T.next_ r q) ∨ (d=0 ∧ (0:Fin 3)=2 ∧ _) at edge
        rcases edge with ⟨rfl,dif⟩|⟨rfl,_,before⟩|⟨_,bad,_⟩
        · have j:d=1:=Fin.ext (by omega)
          have both:f (port r 1)=port r 0:=by rw [←j];rw [e] at to_;exact to_
          have impossible:port (n:=n) (m:=m) r 2=port r 0:=joints.2.symm.trans both
          simp [port] at impossible
        · rw [T.next_left pq before];rfl
        · exact False.elim ((by decide:(0:Fin 3)≠2) bad)
    have follows:f (port p 2)=port q 0:=by rw [←prev];exact to_
    cases o:orientation f p with
    | true=>rfl
    | false=>have rev:=T.backward f cycle edges o;have bad:=rev.1.symm.trans follows;simp [port] at bad
#print axioms first_forward
#print axioms next_forward
end Paper7.GlobalParityHamiltonianGraph.Table

