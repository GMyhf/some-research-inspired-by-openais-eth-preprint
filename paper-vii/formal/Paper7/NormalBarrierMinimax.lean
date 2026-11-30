import Paper7.NormalBarrierCounting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact one-shot minimax for separable binary root probes. The uniform
three nonzero local weights detect every nonzero table on at least 2^w
of 3^w seeds. Against the matching family of rank-one tables, every
possibly zero separable probe detects at most 2^w seeds. -/

namespace Paper7.NormalBarrier.Minimax
open scoped BigOperators

abbrev Word (w:ℕ) := Fin w→Bool
abbrev Table (w:ℕ) := Word w→ZMod 2
abbrev Pair := ZMod 2×ZMod 2
abbrev Probe (w:ℕ) := Fin w→Pair
abbrev Seed (w:ℕ) := Fin w→Fin 3

def atBit (p:Pair) (b:Bool) : ZMod 2 := if b then p.2 else p.1

def triple (a:Fin 3) : Pair := if a=0 then (1,0) else if a=1 then (0,1) else (1,1)

def observe {w:ℕ} (g:Probe w) (A:Table w) := ∑x:Word w,A x*∏i,atBit (g i) (x i)

def uniformProbe {w:ℕ} (a:Seed w) : Probe w := fun i => triple (a i)

def rankOne {w:ℕ} (a:Seed w) : Table w := fun x => ∏i,atBit (triple (a i)) (x i)

def weight (b:ZMod 2) : ℕ := if b≠0 then 1 else 0

def detection {w:ℕ} (A:Table w) := ∑g:Seed w,weight (observe (uniformProbe g) A)

def response {w:ℕ} (g:Probe w) := ∑a:Seed w,weight (observe g (rankOne a))

theorem word_sum {I R:Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R] (w:ℕ) (f:(Fin (w+1)→I)→R) :
    (∑x,f x)=∑i:I,∑x:Fin w→I,f (Fin.cons i x) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (w+1) => I)) f,Fintype.sum_prod_type]
  rfl

def reduce {w:ℕ} (g:Pair) (A:Table (w+1)) : Table w := fun x =>
  A (Fin.cons false x)*g.1+A (Fin.cons true x)*g.2

theorem observe_cons {w:ℕ} (g:Pair) (f:Probe w) (A:Table (w+1)) :
    observe (Fin.cons g f) A=observe f (reduce g A) := by
  rw [observe,word_sum,Finset.sum_comm]
  unfold observe
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.prod_univ_succ,atBit,reduce]
  ring

theorem at_least_two (a b:ZMod 2) (h:a≠0∨b≠0) :
    2≤∑z:Fin 3,weight (a*(triple z).1+b*(triple z).2) := by
  fin_cases a <;> fin_cases b <;> first | decide | contradiction | simp_all

theorem at_most_two (a b:ZMod 2) :
    (∑z:Fin 3,weight ((triple z).1*a+(triple z).2*b))≤2 := by fin_cases a <;> fin_cases b <;> decide

theorem two_directions (w:ℕ) (A:Table w) (some:∃x,A x≠0) : 2^w≤detection A := by
  induction w with
  | zero =>
    obtain ⟨x,nz⟩ := some
    have nzdef : A default≠0 := (show (default:Word 0)=x from Subsingleton.elim ..) ▸ nz
    have eq (g:Seed 0) : observe (uniformProbe g) A=A default := by
      simp [observe]
      exact congrArg A (Subsingleton.elim ..)
    simp only [detection,eq,weight,if_pos nzdef,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,pow_zero]
    simp [Seed]
  | succ n ih =>
    obtain ⟨x,nz⟩ := some
    let y := Fin.tail x
    let f := A (Fin.cons false y)
    let t := A (Fin.cons true y)
    have nz' : f≠0∨t≠0 := by
      have eq : Fin.cons (x 0) y=x := Fin.cons_self_tail x
      cases h:x 0 with
      | false => exact Or.inl (by rw [h] at eq; change A (Fin.cons false y)≠0; rwa [eq])
      | true => exact Or.inr (by rw [h] at eq; change A (Fin.cons true y)≠0; rwa [eq])
    have per (z:Fin 3) : weight (f*(triple z).1+t*(triple z).2)*2^n≤detection (reduce (triple z) A) := by
      by_cases yes:reduce (triple z) A y≠0
      · simpa only [show weight (f*(triple z).1+t*(triple z).2)=1 from if_pos yes,one_mul] using ih _ ⟨y,yes⟩
      · simp [weight,show f*(triple z).1+t*(triple z).2=0 from not_ne_iff.mp yes]
    have all := Finset.sum_le_sum (s := Finset.univ) (fun z _ => per z)
    rw [←Finset.sum_mul] at all
    have low := (Nat.mul_le_mul_right (2^n) (at_least_two f t nz')).trans all
    change _≤∑g:Seed (n+1),weight (observe (uniformProbe g) A)
    rw [word_sum]
    have step (i:Fin 3) (g:Seed n) : uniformProbe (Fin.cons i g)=Fin.cons (triple i) (uniformProbe g) := by
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    simp_rw [step,observe_cons]
    exact (pow_succ' 2 n).le.trans low

theorem rankOne_nonzero {w:ℕ} (a:Seed w) : ∃x,rankOne a x≠0 := by
  let x : Word w := fun i => decide (a i=1)
  refine ⟨x,Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)⟩
  have row (j:Fin 3) : atBit (triple j) (decide (j=1))≠0 := by fin_cases j <;> decide
  exact row _

theorem factor_response {w:ℕ} (g:Probe w) (a:Seed w) :
    observe g (rankOne a)=∏i,((triple (a i)).1*(g i).1+(triple (a i)).2*(g i).2) := by
  unfold observe rankOne
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i:Fin w) (b:Bool) => atBit (triple (a i)) b*atBit (g i) b)]
  apply Finset.prod_congr rfl
  intro i _
  simp [atBit,add_comm]

theorem weight_product {I:Type*} [Fintype I] (f:I→ZMod 2) : weight (∏i,f i)=∏i,weight (f i) := by
  simp only [weight,Fintype.prod_boole,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]

theorem adversarial_cap {w:ℕ} (g:Probe w) : response g≤2^w := by
  unfold response
  simp_rw [factor_response,weight_product]
  rw [←Fintype.prod_sum (fun (i:Fin w) (j:Fin 3) => weight ((triple j).1*(g i).1+(triple j).2*(g i).2))]
  calc
    _ ≤ ∏_i:Fin w,2 := Finset.prod_le_prod' (fun i _ => at_most_two (g i).1 (g i).2)
    _ = _ := by simp

end Paper7.NormalBarrier.Minimax

#print axioms Paper7.NormalBarrier.Minimax.two_directions
#print axioms Paper7.NormalBarrier.Minimax.adversarial_cap
