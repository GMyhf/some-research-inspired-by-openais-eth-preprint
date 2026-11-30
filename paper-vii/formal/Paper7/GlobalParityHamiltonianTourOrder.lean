import Paper7.GlobalParityHamiltonianLanes
import Paper7.GlobalParitySortedCycle

/-! Every allowed tour increases its own occurrence key on every edge
apart from the final public connector. Thus an orientation vector can
admit at most one rooted spanning cycle. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h) (f:Perm (Vertex n m h))
    (cycle:f.IsCycleOn Set.univ) (edges:∀x,T.arc x (f x))
include cycle edges
theorem enters0 {x:Vertex n m h} {p:Fin h} (ext:x≠port p 1) (eq:f x=port p 0):orientation f p=true:=by
  cases o:orientation f p with
  | true=>rfl
  | false=>exact False.elim (ext (f.injective (eq.trans (T.backward f cycle edges o).2.symm)))
theorem enters2 {x:Vertex n m h} {p:Fin h} (ext:x≠port p 1) (eq:f x=port p 2):orientation f p=false:=by
  cases o:orientation f p with
  | false=>rfl
  | true=>exact False.elim (ext (f.injective (eq.trans (T.forward f cycle edges o).2.symm)))
theorem leaves0 {p:Fin h} {x:Vertex n m h} (ext:x≠port p 1) (eq:f (port p 0)=x):orientation f p=false:=by
  cases o:orientation f p with
  | false=>rfl
  | true=>exact False.elim (ext (eq.symm.trans (T.forward f cycle edges o).1))
theorem leaves2 {p:Fin h} {x:Vertex n m h} (ext:x≠port p 1) (eq:f (port p 2)=x):orientation f p=true:=by
  cases o:orientation f p with
  | true=>rfl
  | false=>exact False.elim (ext (eq.symm.trans (T.backward f cycle edges o).1))
omit cycle edges in
theorem max_key (o:Fin h→Bool) (x:Vertex n m h):T.key o x≤T.key o (mark (Fin.last (n+m+2))):=by
  rcases x with i|⟨p,j⟩
  · change block h*i.val≤block h*(n+m+2);exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)
  · have l:T.group_ o p<n+m+2:=by have:=T.group_bound o p;omega
    exact (separated _ _ _ 0 l (offset_lt o p j)).le
theorem increases (x:Vertex n m h) (grows:∃y,T.key (orientation f) x<T.key (orientation f) y):
    T.key (orientation f) x<T.key (orientation f) (f x):=by
  let o:=orientation f
  have E:=edges x
  rcases x with i|⟨p,d⟩
  · rcases eq:f (.inl i) with j|⟨q,b⟩
    · rw [eq] at E;rcases E with ⟨_,nxt|⟨end_,_⟩⟩
      · change block h*i.val<block h*j.val;apply Nat.mul_lt_mul_of_pos_left (by omega);unfold block;omega
      · have at_:i=Fin.last (n+m+2):=Fin.ext end_;obtain ⟨y,higher⟩:=grows;rw [at_] at higher
        exact False.elim ((T.max_key o y).not_gt higher)
    · rw [eq] at E;rcases E with ⟨rfl,who,_⟩|⟨rfl,who⟩
      · have oq:=T.enters0 f cycle edges (by simp [port]) eq
        change block h*i.val<block h*(T.group_ o q)+offset o q 0
        simp only [group_,show o q=true from oq,if_true,who];have:=positive o q 0;omega
      · have oq:=T.enters2 f cycle edges (by simp [port]) eq
        change block h*i.val<block h*(T.group_ o q)+offset o q 2
        rw [group_,show o q=false from oq,if_neg Bool.false_ne_true,who];have:=positive o q 2;omega
  · rcases eq:f (.inr (p,d)) with j|⟨q,b⟩
    · rw [eq] at E;rcases E with ⟨rfl,who,_⟩|⟨rfl,who⟩
      · have op:=T.leaves2 f cycle edges (by simp [port]) eq
        apply separated _ _ _ 0 _ (offset_lt o p 2)
        simp only [group_,op,if_true,who];omega
      · have op:=T.leaves0 f cycle edges (by simp [port]) eq
        apply separated _ _ _ 0 _ (offset_lt o p 0)
        simp only [group_,op,Bool.false_eq_true,if_false,who];omega
    · rw [eq] at E;rcases E with ⟨rfl,near⟩|⟨rfl,rfl,pq⟩|⟨rfl,rfl,pq,ord⟩
      · change block h*T.group_ o p+offset o p d<block h*T.group_ o p+offset o p b
        apply Nat.add_lt_add_left;unfold offset;apply Nat.add_lt_add_left
        cases op:o p with
        | true=>
          have js:=T.forward f cycle edges (show orientation f p=true from op)
          simp only [phase,op,if_true]
          have no10:f (port p 1)≠port p 0:=by rw [js.2];simp [port]
          have no21:f (port p 2)≠port p 1:=by intro t;have bad:=f.injective (t.trans js.1.symm);simp [port] at bad
          fin_cases d <;> fin_cases b <;> first | decide | exact False.elim (no10 eq) | exact False.elim (no21 eq) | norm_num at near
        | false=>
          have js:=T.backward f cycle edges (show orientation f p=false from op)
          simp only [phase,op,Bool.false_eq_true,if_false]
          have no12:f (port p 1)≠port p 2:=by rw [js.2];simp [port]
          have no01:f (port p 0)≠port p 1:=by intro t;have bad:=f.injective (t.trans js.1.symm);simp [port] at bad
          fin_cases d <;> fin_cases b <;> first | decide | exact False.elim (no12 eq) | exact False.elim (no01 eq) | norm_num at near
      · have op:=T.leaves2 f cycle edges (by simp [port]) eq
        have oq:=T.enters0 f cycle edges (by simp [port]) eq
        change block h*T.group_ o p+offset o p 2<block h*T.group_ o q+offset o q 0
        have same:T.group_ o p=T.group_ o q:=by simp only [group_,show o p=true from op,show o q=true from oq,if_true,pq.1.1]
        rw [same];exact Nat.add_lt_add_left (segment_lt o p q 2 0 pq.2.1) _
      · have op:=T.leaves0 f cycle edges (by simp [port]) eq
        have oq:=T.enters2 f cycle edges (by simp [port]) eq
        change block h*T.group_ o p+offset o p 0<block h*T.group_ o q+offset o q 2
        have same:T.group_ o p=T.group_ o q:=by simp only [group_,show o p=false from op,show o q=false from oq,Bool.false_eq_true,if_false,pq]
        rw [same];exact Nat.add_lt_add_left (segment_lt o p q 0 2 ord) _
#print axioms increases
end Paper7.GlobalParityHamiltonianGraph.Table

