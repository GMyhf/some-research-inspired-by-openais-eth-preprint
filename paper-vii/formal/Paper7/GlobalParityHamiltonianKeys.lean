import Paper7.GlobalParityHamiltonianGraph
import Mathlib.Data.Finset.Sort

/-! Distinct increasing keys of the concrete connector and occurrence
vertices after choosing either direction of each three-vertex path. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h) (o:Fin h→Bool)
def group_ (e:Fin h):ℕ:=if o e then (T.owner e).val else n+(T.row e).val
def phase (e:Fin h) (j:Fin 3):ℕ:=if o e then j.val else 2-j.val
def block (h:ℕ):=4*h+4
def offset (e:Fin h) (j:Fin 3):ℕ:=1+4*e.val+phase o e j
def key:Vertex n m h→ℕ
  | .inl i=>block h*i.val
  | .inr (e,j)=>block h*T.group_ o e+offset o e j
theorem phase_lt (e:Fin h) (j:Fin 3):phase o e j<3:=by unfold phase;split;exact j.isLt;omega
theorem offset_lt (e:Fin h) (j:Fin 3):offset o e j<block h:=by have:=phase_lt o e j;have:=e.isLt;unfold offset block;omega
theorem positive (e:Fin h) (j:Fin 3):0<offset o e j:=by unfold offset;omega
theorem separated (a b x y:ℕ) (ord:a<b) (lo:x<block h):block h*a+x<block h*b+y:=by
  have bound:=Nat.mul_le_mul_left (block h) ord;rw [Nat.mul_succ] at bound;omega
theorem same_block {a b x y:ℕ} (left:x<block h) (right:y<block h) (given:block h*a+x=block h*b+y):a=b ∧ x=y:=by
  have eq:a=b:=by rcases lt_trichotomy a b with l|r|g;exact False.elim ((separated a b x y l left).ne given);exact r;exact False.elim ((separated b a y x g right).ne given.symm)
  subst b;exact ⟨rfl,Nat.add_left_cancel given⟩
theorem offset_inj {p q:Fin h} {i j:Fin 3} (eq:offset o p i=offset o q j):p=q ∧ i=j:=by
  have a:=phase_lt o p i;have b:=phase_lt o q j
  unfold offset at eq
  have idx:p=q:=Fin.ext (by omega)
  subst q;refine ⟨rfl,Fin.ext ?_⟩;unfold phase at eq;split at eq <;>have:=i.isLt <;>have:=j.isLt <;>omega
theorem key_inj:Function.Injective (T.key o):=by
  intro x y eq;have zero:0<block h:=by unfold block;omega
  rcases x with a|⟨p,i⟩ <;>rcases y with b|⟨q,j⟩
  · have e:=same_block zero zero (show block h*a.val+0=block h*b.val+0 from eq)
    exact congrArg Sum.inl (Fin.ext e.1)
  · have e:=same_block zero (offset_lt o q j) (show block h*a.val+0=block h*T.group_ o q+offset o q j from eq)
    exact False.elim ((positive o q j).ne e.2)
  · have e:=same_block (offset_lt o p i) zero (show block h*T.group_ o p+offset o p i=block h*b.val+0 from eq)
    exact False.elim ((positive o p i).ne e.2.symm)
  · obtain ⟨_,val⟩:=same_block (offset_lt o p i) (offset_lt o q j) eq
    obtain ⟨rfl,rfl⟩:=offset_inj o val;rfl
theorem segment_lt (p q:Fin h) (i j:Fin 3) (pq:p<q):offset o p i<offset o q j:=by
  have a:=phase_lt o p i;change p.val<q.val at pq;unfold offset;omega
theorem group_bound (p:Fin h):T.group_ o p<n+m:=by unfold group_;split <;>have:=(T.owner p).isLt <;>have:=(T.row p).isLt <;>omega
#print axioms key_inj
end Paper7.GlobalParityHamiltonianGraph.Table

