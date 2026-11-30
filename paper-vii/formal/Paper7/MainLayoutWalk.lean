import Paper7.MainParityExact
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fintype.Pi

/-! MAIN's actual swap-weight operator and its short support. Columns describe
paths of bounded Hamming length. The alternating interpolant is the printed
shifted binomial polynomial. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

noncomputable def alternator (lo k : ℕ) : ℚ[X] :=
  C ((-1:ℚ)^lo)*(C 2*(MainExactParity.indicator k).comp (X-C (lo:ℚ))-1)

theorem alternator_degree (lo k : ℕ) : (alternator lo k).natDegree≤k := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_sub_le ..).trans
  apply max_le _ (by simp)
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_comp,MainExactParity.indicator_degree,natDegree_X_sub_C,Nat.mul_one]

theorem alternator_at (lo k a : ℕ) (ha : a≤k) :
    (alternator lo k).eval ((lo+a:ℕ):ℚ)=(-1:ℚ)^(lo+a) := by
  simp only [alternator,eval_mul,eval_C,eval_sub,eval_one,eval_comp,eval_X,Nat.cast_add,add_sub_cancel_left,
    MainExactParity.indicator_values _ _ ha,pow_add]
  ring

variable {T A : Type} [Fintype T] [DecidableEq T]
abbrev Label (T A : Type) := T→A×A

def exchange (t:T) (u:Label T A) : Label T A := Function.update u t (u t).swap
def full (u:Label T A) : Label T A := fun t => (u t).swap

def pull {B : Type} (g:B→B) : (B→ℚ)→ₗ[ℚ](B→ℚ) where
  toFun f := f ∘ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def weightOp : (Label T A→ℚ)→ₗ[ℚ](Label T A→ℚ) :=
  (2:ℚ)⁻¹ • ∑ t:T, (LinearMap.id - pull (exchange t))

noncomputable def walk : ℕ→((Label T A→ℚ)→ₗ[ℚ](Label T A→ℚ))
  | 0 => LinearMap.id
  | j+1 => weightOp.comp (walk j)

noncomputable def operator (p:ℚ[X]) : (Label T A→ℚ)→ₗ[ℚ](Label T A→ℚ) :=
  (pull full).comp (∑ j∈p.support, p.coeff j • walk j)

theorem weight_apply (x : Label T A→ℚ) (u:Label T A) :
    weightOp x u = (2:ℚ)⁻¹*(∑ t, (x u-x (exchange t u))) := by
  simp [weightOp,pull,LinearMap.sum_apply,Finset.sum_apply]

theorem operator_apply (p:ℚ[X]) (x:Label T A→ℚ) (u:Label T A) :
    operator p x u=∑ j∈p.support, p.coeff j*walk j x (full u) := by
  simp [operator,pull,Finset.sum_apply]

variable [DecidableEq A]

def distance (u v : Label T A) := (Finset.univ.filter (fun t => u t≠v t)).card

theorem distance_exchange (t:T) (u v:Label T A) : distance u v≤distance (exchange t u) v+1 := by
  let s := Finset.univ.filter (fun i => exchange t u i≠v i)
  have sub : Finset.univ.filter (fun i => u i≠v i)⊆insert t s := by
    intro i hi
    by_cases e:i=t
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa [exchange,Function.update_of_ne e] using (Finset.mem_filter.mp hi).2⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

def unitColumn (v:Label T A) (u:Label T A) : ℚ := if u=v then 1 else 0

theorem walk_zero (j : ℕ) (u v : Label T A) (far : j<distance u v) : walk j (unitColumn v) u=0 := by
  induction j generalizing u with
  | zero =>
    have ne : u≠v := fun eq => by subst v; simp [distance] at far
    simp [walk,unitColumn,ne]
  | succ j ih =>
    change weightOp (walk j (unitColumn v)) u=0
    rw [weight_apply]
    have start := ih u (by omega)
    have near (t:T) : walk j (unitColumn v) (exchange t u)=0 :=
      ih _ (by have h := distance_exchange t u v; omega)
    simp [start,near]

def mismatch (u v : Label T A) := Finset.univ.filter (fun t => (v t).1≠(u t).2)

omit [DecidableEq T] in
theorem mismatch_bound (u v : Label T A) : (mismatch u v).card≤distance (full u) v := by
  apply Finset.card_le_card
  intro t ht
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro eq
  exact (Finset.mem_filter.mp ht).2 (congrArg Prod.fst eq).symm

noncomputable def matrix (p : ℚ[X]) (u v:Label T A) : ℚ := operator p (unitColumn v) u

theorem short_entry (p : ℚ[X]) (u v : Label T A) (nz : matrix p u v≠0) :
    (mismatch u v).card≤p.natDegree := by
  by_contra! far
  apply nz
  rw [matrix,operator_apply]
  exact Finset.sum_eq_zero (fun j hj => by rw [walk_zero j _ _
    ((le_natDegree_of_mem_supp _ hj).trans_lt (far.trans_le (mismatch_bound u v))),mul_zero])

variable [Fintype A]

theorem matrix_action (p:ℚ[X]) (x:Label T A→ℚ) (u:Label T A) :
    ∑ v, matrix p u v*x v=operator p x u := by
  classical
  have eq : x = ∑ v, x v • unitColumn v := by
    funext v
    simp [Finset.sum_apply,unitColumn,mul_ite]
  conv_rhs => rw [eq,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,matrix,mul_comm]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.alternator_at
#print axioms Paper7.MainLayout.matrix_action
#print axioms Paper7.MainLayout.short_entry
