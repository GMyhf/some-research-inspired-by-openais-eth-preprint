import Paper7.GlobalParityHamiltonianKeys
import Paper7.GlobalParitySortedCycle

/-! The gap-free connector ranks bound each consecutive vertex. All
three phases of every occurrence are present, with explicit keys. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h) (o:Fin h→Bool)
def level:Vertex n m h→ℕ | .inl i=>i.val | .inr (p,_)=>T.group_ o p
def off:Vertex n m h→ℕ | .inl _=>0 | .inr (p,j)=>offset o p j
def turn (p:Fin h) (i:Fin 3):Fin 3:=if o p then i else ⟨2-i.val,by omega⟩
def atSlot (p:Fin h) (i:Fin 3):Vertex n m h:=port p (turn o p i)
theorem turn_twice (p:Fin h) (i:Fin 3):turn o p (turn o p i)=i:=by
  apply Fin.ext;cases eq:o p <;>simp only [turn,eq,Bool.false_eq_true,if_false,if_true];have:=i.isLt;omega
theorem slot_key (p:Fin h) (i:Fin 3):T.key o (atSlot o p i)=block h*T.group_ o p+(1+4*p.val+i.val):=by
  change _+(1+4*p.val+phase o p (turn o p i))=_
  cases eq:o p <;>simp only [turn,phase,eq,Bool.false_eq_true,if_false,if_true];have:=i.isLt;omega
theorem slot_lt_iff (p q:Fin h) (i j:Fin 3) (grp:T.group_ o p=T.group_ o q):
    T.key o (atSlot o p i)<T.key o (atSlot o q j) ↔ p<q ∨ (p=q ∧ i<j):=by
  rw [slot_key,slot_key,grp,Nat.add_lt_add_iff_left]
  have a:=i.isLt;have b:=j.isLt
  change _ ↔ p.val<q.val ∨ (p=q ∧ i.val<j.val);rw [Fin.ext_iff];omega
theorem decompose (x:Vertex n m h):T.key o x=block h*T.level o x+off o x:=by cases x with | inl i=>exact (Nat.add_zero _).symm | inr pair=>rfl
theorem off_bound (x:Vertex n m h):off o x<block h:=by cases x with | inl i=>change 0<4*h+4;omega | inr pair=>exact offset_lt ..
theorem lt_of_level {x y:Vertex n m h} (less:T.level o x<T.level o y):T.key o x<T.key o y:=by
  rw [decompose,decompose];exact separated _ _ _ _ less (off_bound o x)
theorem level_mono {x y:Vertex n m h} (le:T.key o x≤T.key o y):T.level o x≤T.level o y:=
  le_of_not_gt (fun gt=>le.not_gt (T.lt_of_level o gt))
theorem beforeSlot (p:Fin h) (i:Fin 3) (v:Fin (n+m+3)) (eq:v.val=T.group_ o p):T.key o (mark v)<T.key o (atSlot o p i):=by
  rw [slot_key];change block h*v.val<_;rw [eq];omega
theorem nextLevel {x y:Vertex n m h} (adj:GlobalParitySortedCycle.Neighbor (T.key o) x y)
    (diff:T.level o x<T.level o y):
    ∃v:Fin (n+m+3),y=mark v ∧ v.val=T.level o x+1:=by
  have within:T.level o y<n+m+3:=by rcases y with j|⟨q,b⟩;exact j.isLt;exact (T.group_bound o q).trans (by omega)
  let v:Fin (n+m+3):=⟨T.level o x+1,by omega⟩
  have vlt:T.key o x<T.key o (mark v):=T.lt_of_level o (Nat.lt_succ_self _)
  have y_le:=adj.2 _ vlt
  have vl:T.level o y≤v.val:=T.level_mono o y_le
  have eq:T.level o y=v.val:=by change T.level o y≤T.level o x+1 at vl;change _=T.level o x+1;omega
  have my:T.key o (mark v)≤T.key o y:=by
    change block h*v.val≤_;rw [decompose,eq];omega
  exact ⟨v,T.key_inj o (le_antisymm y_le my),rfl⟩
theorem none_between {x y z:Vertex n m h} (adj:GlobalParitySortedCycle.Neighbor (T.key o) x y)
    (a:T.key o x<T.key o z) (b:T.key o z<T.key o y):False:=b.not_ge (adj.2 z a)
theorem start_phase {p:Fin h} {b:Fin 3} {x:Vertex n m h} (adj:GlobalParitySortedCycle.Neighbor (T.key o) x (atSlot o p b))
    (beg:T.key o x<T.key o (atSlot o p 0)):b=0:=by
  apply Fin.ext;by_contra! nz
  have ord:(0:Fin 3)<b:=by change 0<b.val;change b.val≠0 at nz;omega
  exact T.none_between o adj beg ((T.slot_lt_iff o p p 0 b rfl).mpr (.inr ⟨rfl,ord⟩))
theorem end_phase {p:Fin h} {b:Fin 3} {y:Vertex n m h} (adj:GlobalParitySortedCycle.Neighbor (T.key o) (atSlot o p b) y)
    (end_:T.key o (atSlot o p 2)<T.key o y):b=2:=by
  apply Fin.ext;by_contra! ne
  have ord:b<(2:Fin 3):=by change b.val<2;change b.val≠2 at ne;have:=b.isLt;omega
  exact T.none_between o adj ((T.slot_lt_iff o p p b 2 rfl).mpr (.inr ⟨rfl,ord⟩)) end_
#print axioms nextLevel
#print axioms start_phase
end Paper7.GlobalParityHamiltonianGraph.Table

