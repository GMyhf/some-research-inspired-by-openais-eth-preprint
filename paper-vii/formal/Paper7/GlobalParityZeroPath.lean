import Paper7.GlobalParitySingleRead
import Mathlib.Data.Nat.Log

/-! Follow the actual all-zero branch of an arbitrary adaptive parity decision
tree. Every sparse difference invisible to these particular tests follows
exactly the same branch, including its stopping time. -/
noncomputable section
namespace Paper7.GlobalParityZeroPath
open Finset GlobalParitySingleRead
open scoped BigOperators Classical
variable {I:Type} [Fintype I]
inductive Tree (I:Type) where
  | stop (answer:Bool)
  | ask (q:Probe I) (zero nonzero:Tree I)
def Tree.run (S:Finset I):Tree I→Bool
  | .stop x=>x
  | .ask q l r=>if q.eval S=0 then l.run S else r.run S
def Tree.path:Tree I→List (Probe I)
  | .stop _=>[]
  | .ask q l r=>q::(if q.eval ∅=0 then l.path else r.path)
def Tree.transcript (T:Tree I) (S:Finset I):Fin T.path.length→F:=fun i=>(T.path[i]).delta S
theorem Tree.follows (T:Tree I) (S:Finset I) (invisible:∀q∈T.path,q.delta S=0):T.run S=T.run ∅:=by
  induction T with
  | stop a=>rfl
  | ask q l r hl hr=>
    have a:q.delta S=0:=invisible q (List.mem_cons_self ..)
    have b:q.eval S=q.eval ∅:=by rw [Probe.eval,Probe.eval,a,empty]
    by_cases yes:q.eval ∅=0
    · rw [Tree.run,Tree.run,b,if_pos yes,if_pos yes]
      apply hl;intro t h;apply invisible;simpa only [Tree.path,if_pos yes,List.mem_cons] using (Or.inr h:t=q ∨ t∈l.path)
    · rw [Tree.run,Tree.run,b,if_neg yes,if_neg yes]
      apply hr;intro t h;apply invisible;simpa only [Tree.path,if_neg yes,List.mem_cons] using (Or.inr h:t=q ∨ t∈r.path)
def Correct (T:Tree I) (t:ℕ):Prop:=∀S:Finset I,S.card≤t→T.run S=decide S.Nonempty
theorem separates (T:Tree I) (t:ℕ) (h:Correct T t) (S R:Finset I) (small:S.card+R.card≤t)
    (same:T.transcript S=T.transcript R):S=R:=by
  by_contra ne
  let Z:=diff S R
  have yes:Z.Nonempty:=diff_ne S R ne
  have invisible:∀q∈T.path,q.delta Z=0:=by
    intro q occurs;obtain ⟨i,rfl⟩:=List.mem_iff_get.mp occurs
    have eq:(T.path.get i).delta S=(T.path.get i).delta R:=congrFun same i
    change (T.path.get i).delta (diff S R)=0;rw [read_diff,eq,twice]
  have path:=T.follows Z invisible
  have real_:=h Z ((diff_size S R).trans small)
  have no:=h ∅ (by simp)
  rw [path,no] at real_;simp [yes] at real_

abbrev Ball (I:Type) [Fintype I] (r:ℕ):=Σ i:Fin (r+1), ↥((univ:Finset I).powersetCard i.val)
def underlying (z:Ball I r):Finset I:=z.2.val
theorem size_ (z:Ball I r):(underlying z).card=z.1.val:=(mem_powersetCard.mp z.2.property).2
theorem recover (a b:Ball I r) (eq:underlying a=underlying b):a=b:=by
  obtain ⟨i,x⟩:=a;obtain ⟨j,y⟩:=b
  have same:i=j:=Fin.ext ((size_ ⟨i,x⟩).symm.trans ((congrArg Finset.card eq).trans (size_ ⟨j,y⟩)))
  subst j;exact congrArg (Sigma.mk i) (Subtype.ext eq)
def mass (M r:ℕ):=∑i:Fin (r+1),M.choose i.val
theorem lower (T:Tree I) (t:ℕ) (h:Correct T t):mass (Fintype.card I) (t/2)≤2^T.path.length:=by
  let r:=t/2
  let f:Ball I r→(Fin T.path.length→F):=fun z=>T.transcript (underlying z)
  have inject:Function.Injective f:=by
    intro a b eq;apply recover;apply separates T t h _ _ _ eq
    rw [size_,size_];have ha:=a.1.isLt;have hb:=b.1.isLt;dsimp only [r] at ha hb;omega
  have count:=Fintype.card_le_of_injective f inject
  simpa only [Ball,Fintype.card_sigma,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,mass,r] using count
theorem answers (T:Tree I) (t:ℕ) (h:Correct T t):
    Nat.clog 2 (mass (Fintype.card I) (t/2))≤T.path.length:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (lower T t h)
#print axioms answers
end Paper7.GlobalParityZeroPath
end
