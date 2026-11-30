import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Conditional expectation for integer-valued local terms on actual
vertex seeds. A term enumerates only the labels in its own support.
Ties are resolved by the smallest public candidate identifier. -/
noncomputable section
namespace Paper7.FourCloneMoment.Conditional
open scoped BigOperators
variable {n q h:ℕ}
abbrev Seed (n q:ℕ):=Fin n→Option (Fin q)
structure Term (n q h:ℕ) where
  used:Finset (Fin n)
  bound:used.card≤h
  value:(used→Fin q)→ℤ
def fill (x:Seed n q) (t:Term n q h) (v:t.used→Fin q) (j:t.used):Fin q:=(x j.val).getD (v j)
def term (x:Seed n q) (t:Term n q h):ℤ:=q^(h-t.used.card)*∑v:t.used→Fin q,t.value (fill x t v)
def score (T:List (Term n q h)) (x:Seed n q):ℤ:=(T.map (term x)).sum
def set_ (x:Seed n q) (j:Fin n) (a:Fin q):=Function.update x j (some a)
def swap {I:Type} [DecidableEq I] (j:I):(Fin q×(I→Fin q))≃(Fin q×(I→Fin q)) where
  toFun z:=(z.2 j,Function.update z.2 j z.1)
  invFun z:=(z.2 j,Function.update z.2 j z.1)
  left_inv z:=by apply Prod.ext <;> simp [Function.update_self,Function.update_idem]
  right_inv z:=by apply Prod.ext <;> simp [Function.update_self,Function.update_idem]

theorem one_step (x:Seed n q) (t:Term n q h) (j:Fin n) (fresh:x j=none):
    ∑a:Fin q,term (set_ x j a) t=(q:ℤ)*term x t:=by
  unfold term;rw [←Finset.mul_sum]
  have all_: (∑a:Fin q,∑v:t.used→Fin q,t.value (fill (set_ x j a) t v))=q*(∑v:t.used→Fin q,t.value (fill x t v)):=by
    by_cases hit:j∈t.used
    · let i:t.used:=⟨j,hit⟩
      let f:=fun z:Fin q×(t.used→Fin q)=>t.value (fill x t z.2)
      have equal_ (z:Fin q×(t.used→Fin q)):t.value (fill (set_ x j z.1) t z.2)=f (swap i z):=by
        apply congrArg t.value;funext e
        by_cases e_:i=e
        · subst e;simp [i,fill,set_,swap,fresh]
        · have different:e.val≠j:=fun eq_=>e_ (Subtype.ext eq_.symm)
          simp [fill,set_,swap,different,Ne.symm e_]
      rw [←Fintype.sum_prod_type (fun z:Fin q×(t.used→Fin q)=>t.value (fill (set_ x j z.1) t z.2))]
      simp_rw [equal_]
      rw [(swap i).sum_comp f,Fintype.sum_prod_type]
      simp [f]
    · have eq_ (a:Fin q) (v:t.used→Fin q):fill (set_ x j a) t v=fill x t v:=by
        funext i
        have h:i.val≠j:=fun eq_=>hit (eq_ ▸ i.property)
        simp [fill,set_,h]
      simp [eq_]
  rw [all_];ring

theorem score_step (x:Seed n q) (T:List (Term n q h)) (j:Fin n) (fresh:x j=none):
    ∑a:Fin q,score T (set_ x j a)=(q:ℤ)*score T x:=by
  induction T with
  | nil=>simp [score]
  | cons u us ih=>
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib,one_step x u j fresh,ih,mul_add]

def best (T:List (Term n q h)) (x:Seed n q) (j:Fin n) (pos:0<q):Fin q:=
  let a:Fin q:=⟨0,pos⟩
  (List.finRange q).foldl (fun old test=>if score T (set_ x j test)<score T (set_ x j old) then test else old) a

theorem minimum {α:Type} (val:α→ℤ) (xs:List α) (start:α) :
    let answer:=xs.foldl (fun old test=>if val test<val old then test else old) start
    val answer≤val start ∧ ∀a∈xs,val answer≤val a:=by
  induction xs generalizing start with
  | nil=>simp
  | cons a as ih=>
    let next:=if val a<val start then a else start
    have side:val next≤val start ∧ val next≤val a:=by dsimp only [next];split <;> omega
    have rec_:=ih next
    refine ⟨rec_.1.trans side.1,?_⟩
    intro b occurs
    rcases List.mem_cons.mp occurs with rfl|rest
    · exact rec_.1.trans side.2
    · exact rec_.2 _ rest

theorem decreases (x:Seed n q) (T:List (Term n q h)) (j:Fin n) (pos:0<q) (fresh:x j=none):
    score T (set_ x j (best T x j pos))≤score T x:=by
  let v:=fun a:Fin q=>score T (set_ x j a)
  let win:=best T x j pos
  have m:∀a:Fin q,v win≤v a:=fun a=>(minimum v (List.finRange q) ⟨0,pos⟩).2 _ (List.mem_finRange a)
  have s: (q:ℤ)*v win≤∑a:Fin q,v a:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using (Finset.sum_le_sum (s:=Finset.univ) (fun a _=>m a))
  have after:=s.trans_eq (score_step x T j fresh)
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast pos:(0:ℤ)<q)).mp after

end Paper7.FourCloneMoment.Conditional
#print axioms Paper7.FourCloneMoment.Conditional.decreases
