import Paper7.GlobalParityHamiltonianPermission
import Paper7.RootedWalk

/-! The physical loopless ordinary permission host, split into two
nonempty blocks. All internal and forward edges are open. Every backward
edge has its own independent complete list of K private unary signs. -/
noncomputable section
namespace Paper7.GlobalLayout.Host
open Equiv Equiv.Perm RootedWalk GlobalParityHamiltonianPermission PermanentEncoding HamiltonianWitness
open GlobalParityHamiltonianHard HCSwitch DefinitionalCNF
open scoped Classical

abbrev N (a b:ℕ):ℕ:=a+1+b+1
abbrev V (a b:ℕ):=Fin (N a b)
def B {a b:ℕ} (x:V a b):Prop:=a+1≤x.val
def last (a b:ℕ):V a b:=Fin.last (a+1+b)
def left {a b:ℕ} (x:Fin (a+1)):V a b:=⟨x.val,by unfold N;omega⟩
def right {a b:ℕ} (x:Fin (b+1)):V a b:=⟨a+1+x.val,by unfold N;omega⟩
abbrev Pin (a b K:ℕ):=(Fin (b+1)×Fin (a+1))→Fin K→Bool
def bits {a b K:ℕ} (u:Pin a b K) (x y:V a b) (j:Fin K):Bool:=
  if h:B x ∧ ¬B y then u (⟨x.val-(a+1),by have:=x.isLt;unfold N at this;unfold B at h;omega⟩,⟨y.val,by unfold B at h;omega⟩) j else true
def graph {a b K:ℕ} (u:Pin a b K) (x y:V a b):Bool:=decide (x≠y ∧ ∀j,bits u x y j=true)
def result {a b K:ℕ} (u:Pin a b K):Prop:=∃e,∀j,u e j=true

theorem far {a b:ℕ}:¬B (0:V a b) ∧ B (last a b):=by unfold B last;change ¬a+1≤0 ∧ a+1≤a+1+b;omega

theorem closes {a b K:ℕ} (u:Pin a b K) (f:Supported (graph u)):result u:=by
  by_contra absent
  have stays (x:V a b) (hx:B x):B (f.val x):=by
    by_contra h
    have every:∀j,bits u x (f.val x) j=true:=(of_decide_eq_true (f.property.2 x)).2
    have cut:B x ∧ ¬B (f.val x):=⟨hx,h⟩
    simp only [bits,dif_pos cut] at every
    exact absent ⟨_,every⟩
  have staysN (i:ℕ):B ((f.val^i) (last a b)):=by
    induction i with
    | zero=>exact far.2
    | succ i ih=>rw [pow_succ',Perm.mul_apply];exact stays _ ih
  obtain ⟨i,eq_⟩:=(f.property.1.2 (Set.mem_univ (last a b)) (Set.mem_univ (0:V a b))).exists_nat_pow_eq
  exact far.1 (eq_ ▸ staysN i)

theorem swap_class {X:Type} [DecidableEq X] (P:X→Prop) (r s:X) (same:P r↔P s) (x:X):
    P (Equiv.swap r s x)↔P x:=by
  by_cases h:x=r
  · subst x;simpa only [swap_apply_left] using same.symm
  by_cases j:x=s
  · subst x;simpa only [swap_apply_right] using same
  · rw [swap_apply_of_ne_of_ne h j]

def order {a b:ℕ} (l:Fin (a+1)) (r:Fin (b+1)):Perm (V a b):=
    (Equiv.swap (0:V a b) (left l))*(Equiv.swap (last a b) (right r))
theorem order_class {a b:ℕ} (l:Fin (a+1)) (r:Fin (b+1)) (x:V a b):B (order l r x)↔B x:=by
  have lo:¬B (left l:V a b):=by change ¬a+1≤l.val;omega
  have hi:B (right r:V a b):=by change a+1≤a+1+r.val;omega
  exact (swap_class B _ _ (iff_of_false far.1 lo) _).trans (swap_class B _ _ (iff_of_true far.2 hi) x)

theorem ends {a b:ℕ} (l:Fin (a+1)) (r:Fin (b+1)):order l r 0=left l ∧ order l r (last a b)=right r:=by
  have lo:¬B (left l:V a b):=by change ¬a+1≤l.val;omega
  have hi:B (right r:V a b):=by change a+1≤a+1+r.val;omega
  have z0:(0:V a b)≠last a b:=fun e=>far.1 (e ▸ far.2)
  have zr:(0:V a b)≠right r:=fun e=>far.1 (e ▸ hi)
  have lr:(right r:V a b)≠left l:=fun e=>lo (e ▸ hi)
  simp [order,Perm.mul_apply,swap_apply_of_ne_of_ne z0 zr,swap_apply_of_ne_of_ne zr.symm lr]

theorem rotation_distinct {a b:ℕ} (i:V a b):finRotate (N a b) i≠i:=by
  by_cases last_:i=last a b
  · subst i;rw [show finRotate (N a b) (last a b)=0 from finRotate_last];exact fun h=>far.1 (h ▸ far.2)
  · have e:((finRotate (N a b)) i).val=i.val+1:=coe_finRotate_of_ne_last last_
    intro same;rw [same] at e;omega

theorem cycle {a b K:ℕ} (u:Pin a b K) (h:result u):Nonempty (Supported (graph u)):=by
  obtain ⟨⟨r,l⟩,live⟩:=h
  let e:=order l r
  refine ⟨⟨successor e,successor_spans e,?_⟩⟩
  intro x;obtain ⟨i,rfl⟩:=e.surjective x;rw [successor_on]
  apply decide_eq_true;refine ⟨fun same=>rotation_distinct _ (e.injective same).symm,?_⟩
  intro j;unfold bits;split
  · rename_i cut
    have lo:=((order_class l r i).mp cut.1)
    have hi:¬B (finRotate (N a b) i):=fun hh=>cut.2 ((order_class l r _).mpr hh)
    have last_:i=last a b:=by
      by_contra ne
      have step:((finRotate (N a b)) i).val=i.val+1:=coe_finRotate_of_ne_last ne
      apply hi
      unfold B at lo ⊢
      omega
    subst i
    have wz:e (finRotate (N a b) (last a b))=left l:=by rw [show finRotate (N a b) (last a b)=0 from finRotate_last];exact (ends l r).1
    have wr:e (last a b)=right r:=(ends l r).2
    convert live j using 1
    congr 2 <;>apply Fin.ext
    · change (e (last a b)).val-(a+1)=r.val;rw [wr];change a+1+r.val-(a+1)=r.val;omega
    · change (e ((finRotate (N a b)) (last a b))).val=l.val
      rw [wz];rfl
  · rfl

def signed {a b K:ℕ} (u:Pin a b K) (e:Edge (loopless (N a b))) (j:Fin K):Bool:=bits u e.val.1 e.val.2 j
def formula {a b K:ℕ} (u:Pin a b K):=HCPermissions.immutable (loopless (N a b)) (0:V a b)
    (OrdinaryPermissions.bits (fun _=>true) (signed u))

theorem ordinary {a b K:ℕ} (u:Pin a b K):Nonempty (OrdinaryPermissions.model (formula u))↔result u:=by
  let D:=loopless (N a b);let root:V a b:=0
  let pass:=((HCPermissions.model_fixed D root (fun _=>true) (signed u)).trans (HCPermissions.availability D root (signed u)))
  have exact_:∀c:CycleSet (src D) (dst D),(∀e,c.val.val e=true→∀j,signed u e j=true)↔(∀e,c.val.val e=true→gate (graph u) e=true):=by
    intro c;constructor
    · intro h e he;apply decide_eq_true;refine ⟨of_decide_eq_true e.property,h e he⟩
    · intro h e he;exact (of_decide_eq_true (h e he)).2
  let q:=pass.trans ((Equiv.subtypeEquivRight exact_).trans (filtered (graph u) (by intro i;simp [graph])))
  exact ⟨fun ⟨x⟩=>closes u (q x),fun yes_=>let ⟨y⟩:=cycle u yes_;⟨q.symm y⟩⟩

end Paper7.GlobalLayout.Host
#print axioms Paper7.GlobalLayout.Host.ordinary
