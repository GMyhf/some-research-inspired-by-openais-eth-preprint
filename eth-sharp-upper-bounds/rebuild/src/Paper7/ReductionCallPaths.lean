import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A recursive execution pays its actual children. The exponent is
the maximum sum on a real dependency path, including repeated calls. -/

namespace Paper7.ReductionCalls
open scoped BigOperators

inductive Tree where
  | node (localWork a b n : ℕ) (children : Fin n→Tree)

def work : Tree→ℕ
  | .node localWork _ _ _ children=>localWork+∑i,work (children i)

def budget : Tree→ℕ
  | .node _ a b _ children=>1+a+b+Finset.univ.sup (fun i=>budget (children i))

def Valid : Tree→Prop
  | .node localWork a b n children=>localWork≤2^a ∧ n≤2^b ∧ ∀i,Valid (children i)

theorem exponential (t : Tree) (valid : Valid t) : work t+1≤2^(budget t) := by
  induction t with
  | node localWork a b n children ih=>
    obtain ⟨localBound,childrenBound,childrenValid⟩:=valid
    let B:=Finset.univ.sup (fun i=>budget (children i))
    have all:∀i,work (children i)+1≤2^B:=by
      intro i
      exact (ih i (childrenValid i)).trans
        (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f:=fun i=>budget (children i)) (Finset.mem_univ i)))
    have summed:(∑i,work (children i))+n≤n*2^B:=by
      have h:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin n)))=>all i)
      simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using h
    have oneA:1≤2^a:=Nat.one_le_two_pow
    have oneB:1≤2^b:=Nat.one_le_two_pow
    have oneM:1≤2^B:=Nat.one_le_two_pow
    have e:2^(budget (.node localWork a b n children))=2*2^a*2^b*2^B:=by
      simp only [budget,pow_add,pow_one];ring
    rw [e]
    change localWork+(∑i,work (children i))+1≤_
    have aStep:2^a≤2^a*2^b:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a) oneB
    have aBound:2^a≤2^a*2^b*2^B:=aStep.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a*2^b) oneM)
    have restBound:2^b*2^B≤2^a*2^b*2^B:=by
      simpa only [Nat.one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (2^b*2^B) oneA
    by_cases empty:n=0
    · subst n;simp only [Fin.sum_univ_zero]
      calc
        localWork+0+1≤2^a+2^a:=by omega
        _≤(2^a*2^b*2^B)+(2^a*2^b*2^B):=Nat.add_le_add aBound aBound
        _=2*2^a*2^b*2^B:=by ring
    · have length:1≤n:=Nat.one_le_iff_ne_zero.mpr empty
      have larger:n*2^B≤2^b*2^B:=Nat.mul_le_mul_right _ childrenBound
      calc
        localWork+(∑i,work (children i))+1≤2^a+2^b*2^B:=by omega
        _≤(2^a*2^b*2^B)+(2^a*2^b*2^B):=Nat.add_le_add aBound restBound
        _=2*2^a*2^b*2^B:=by ring

inductive Path : Tree→List ℕ→Prop where
  | leaf (localWork a b : ℕ) (children : Fin 0→Tree) : Path (.node localWork a b 0 children) [1+a+b]
  | child (localWork a b n : ℕ) (children : Fin n→Tree) (i : Fin n) (p : List ℕ) :
      Path (children i) p→Path (.node localWork a b n children) ((1+a+b)::p)

theorem path_bound {t : Tree} {p : List ℕ} (h : Path t p) : p.sum≤budget t := by
  induction h with
  | leaf localWork a b children=>simp [budget]
  | child localWork a b n children i p hp ih=>
    have parent:budget (children i)≤Finset.univ.sup (fun i=>budget (children i)):=
      Finset.le_sup (f:=fun i=>budget (children i)) (Finset.mem_univ i)
    change 1+a+b+p.sum≤1+a+b+Finset.univ.sup (fun i=>budget (children i))
    exact Nat.add_le_add_left (ih.trans parent) _

theorem path_attained (t : Tree) : ∃p,Path t p ∧ p.sum=budget t := by
  induction t with
  | node localWork a b n children ih=>
    by_cases zero:n=0
    · subst n
      refine ⟨[1+a+b],Path.leaf ..,?_⟩
      simp [budget]
    · have nonempty:(Finset.univ:Finset (Fin n)).Nonempty:=
        ⟨⟨0,Nat.pos_of_ne_zero zero⟩,Finset.mem_univ _⟩
      obtain ⟨i,_,largest⟩:=Finset.exists_mem_eq_sup Finset.univ nonempty (fun i=>budget (children i))
      obtain ⟨p,hp,eq⟩:=ih i
      refine ⟨(1+a+b)::p,Path.child _ _ _ _ _ _ _ hp,?_⟩
      simp only [List.sum_cons,budget,eq,largest]

theorem actual_path_bound (t : Tree) (valid : Valid t) :
    ∃p,Path t p ∧ (∀q,Path t q→q.sum≤p.sum) ∧ work t+1≤2^p.sum := by
  obtain ⟨p,hp,eq⟩:=path_attained t
  exact ⟨p,hp,fun q hq=>by rw [eq];exact path_bound hq,by rw [eq];exact exponential t valid⟩

#print axioms exponential
#print axioms path_bound
#print axioms actual_path_bound
end Paper7.ReductionCalls
