import Paper7.GlobalParityHamiltonianNeighbors
import Paper7.GlobalParityHamiltonianAssignment

/-! For a given Boolean assignment the false occurrences follow their
chosen variable lanes, while true occurrences follow their clause lanes. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h)
def direction (x:Fin n→Bool) (p:Fin h):Bool:=decide (x (T.owner p)≠T.sign p)
def Both:Prop:=∀v:Fin n,∀b:Bool,∃p:Fin h,T.owner p=v ∧ T.sign p=b
def Satisfies (x:Fin n→Bool):Prop:=∀c:Fin m,∃p:Fin h,T.row p=c ∧ x (T.owner p)=T.sign p
variable (x:Fin n→Bool)
theorem lane_direction {p q:Fin h} (lane:T.lane p q):T.direction x p=T.direction x q:=by simp only [direction,lane.1,lane.2]
theorem same_lane {p q:Fin h} (eq:T.lane p q) (op:T.direction x p=true):T.group_ (T.direction x) p=T.group_ (T.direction x) q:=by
  have oq: T.direction x q=true:=(T.lane_direction x eq).symm.trans op
  simp only [group_,op,oq,if_true,eq.1]
theorem compatible {p q:Fin h} (g:T.group_ (T.direction x) p=T.group_ (T.direction x) q):
    (T.direction x p=true ∧ T.direction x q=true ∧ T.lane p q) ∨
    (T.direction x p=false ∧ T.direction x q=false ∧ T.row p=T.row q):=by
  have hp:=(T.owner p).isLt;have hq:=(T.owner q).isLt
  cases ep:T.direction x p <;>cases eq:T.direction x q
  all_goals simp only [group_,ep,eq,Bool.false_eq_true,if_true,if_false] at g
  · right;exact ⟨rfl,rfl,Fin.ext (by omega)⟩
  · omega
  · omega
  · left;have own:T.owner p=T.owner q:=Fin.ext g
    have dp:x (T.owner p)≠T.sign p:=of_decide_eq_true ep
    have dq:x (T.owner q)≠T.sign q:=of_decide_eq_true eq
    rw [own] at dp
    have s:T.sign p=T.sign q:=by cases a:T.sign p <;>cases b:T.sign q <;>cases c:x (T.owner q) <;>simp_all
    exact ⟨rfl,rfl,own,s⟩
theorem populated (both:T.Both) (sat:T.Satisfies x) (i:ℕ) (lt:i<n+m):∃p,T.group_ (T.direction x) p=i:=by
  by_cases low:i<n
  · let v:Fin n:=⟨i,low⟩
    obtain ⟨p,who,sign_⟩:=both v (!x v)
    have op:T.direction x p=true:=by simp [direction,who,sign_]
    refine ⟨p,?_⟩;simp only [group_,op,if_true,who];rfl
  · let c:Fin m:=⟨i-n,by omega⟩
    obtain ⟨p,who,bit⟩:=sat c
    have op:T.direction x p=false:=by simp [direction,bit]
    refine ⟨p,?_⟩;simp only [group_,op,Bool.false_eq_true,if_false,who];change n+(i-n)=i;omega

theorem adjacent (both:T.Both) (sat:T.Satisfies x) (v w:Vertex n m h)
    (adj:T.Adj (T.direction x) v w):T.arc v w:=by
  let o:=T.direction x
  rcases v with i|⟨p,a⟩ <;>rcases w with j|⟨q,b⟩
  · obtain ⟨s,empty⟩:=T.mark_mark o adj
    refine ⟨?_,.inl s⟩;by_contra! low
    obtain ⟨p,at_⟩:=T.populated x both sat i.val low;exact empty p at_
  · let b':=turn o q b;have same:atSlot (n:=n) (m:=m) o q b'=.inr (q,b):=by unfold atSlot b';rw [turn_twice];rfl
    rw [←same] at adj ⊢
    obtain ⟨group,b0,first⟩:=T.mark_slot o adj
    rw [b0]
    cases qdir:o q with
    | true=>
      left; refine ⟨by simp [turn,qdir],?_,?_⟩
      · simpa only [group_,qdir,if_true] using group.symm
      · intro z lane;exact first z ((T.same_lane x lane qdir).symm.trans group)
    | false=>right;refine ⟨by simp [turn,qdir],?_⟩;simpa only [group_,qdir,Bool.false_eq_true,if_false] using group.symm
  · let a':=turn o p a;have va:atSlot (n:=n) (m:=m) o p a'=.inr (p,a):=by unfold atSlot a';rw [turn_twice];rfl
    rw [←va] at adj ⊢;obtain ⟨target,a2,last⟩:=T.slot_mark o adj;rw [a2]
    cases pd:o p with
    | true=>
      left;refine ⟨by simp [turn,pd],?_,?_⟩
      · simpa only [group_,pd,if_true] using target
      · intro z lane;exact last z (T.same_lane x lane pd).symm
    | false=>right;refine ⟨by simp [turn,pd],?_⟩;simpa only [group_,pd,Bool.false_eq_true,if_false] using target
  · let a':=turn o p a;let b':=turn o q b
    have va:atSlot (n:=n) (m:=m) o p a'=.inr (p,a):=by unfold atSlot a';rw [turn_twice];rfl
    have wb:atSlot (n:=n) (m:=m) o q b'=.inr (q,b):=by unfold atSlot b';rw [turn_twice];rfl
    rw [←va,←wb] at adj ⊢
    obtain ⟨group,inside|across⟩:=T.slot_slot o adj
    · obtain ⟨rfl,step⟩:=inside
      left;refine ⟨rfl,?_⟩
      cases pd:o p with
      | true=>left;simpa only [turn,pd,if_true] using step
      | false=>right;change (turn o p b').val+1=(turn o p a').val;simp only [turn,pd,Bool.false_eq_true,if_false];have:=a'.isLt;have:=b'.isLt;omega
    · obtain ⟨ord,a2,b0,next⟩:=across;rw [a2,b0]
      rcases T.compatible x group with ⟨pd,qd,lane⟩|⟨pd,qd,r⟩
      · right;left;refine ⟨by simp only [turn,show o p=true from pd,if_true],by simp only [turn,show o q=true from qd,if_true],lane,ord,?_⟩
        intro z same zlt;exact next z (T.same_lane x same pd).symm zlt
      · right;right;exact ⟨by simp [turn,show o p=false from pd],by simp [turn,show o q=false from qd],r,ord⟩
#print axioms adjacent
end Paper7.GlobalParityHamiltonianGraph.Table

