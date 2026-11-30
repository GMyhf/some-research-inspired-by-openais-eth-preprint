import Paper7.MainLayoutWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The source's concrete symmetric/antisymmetric two-coordinate basis.
Its completeness identity is proved by the at most two nonzero terms, then
tensorized across the nodes. -/

namespace Paper7.MainLayout
open scoped BigOperators

variable {A R T : Type} [LinearOrder A] [CommRing R]

def sign (k : A×A) : R := if k.2<k.1 then -1 else 1

def atom (k x : A×A) : R := if x=k then 1 else if x=k.swap then sign k else 0

def normSq (k : A×A) : ℚ := if k.swap=k then 1 else 2

theorem sign_sq (k : A×A) : sign (R := R) k*sign k=1 := by simp [sign]; split <;> simp

theorem sign_diag {k : A×A} (h:k.swap=k) : sign (R := R) k=1 := by
  have e : k.2=k.1 := congrArg Prod.fst h
  simp [sign,e]

theorem sign_swap {k : A×A} (h:k.swap≠k) : sign (R := R) k.swap= - sign k := by
  have ne : k.1≠k.2 := fun he => h (Prod.ext he.symm he)
  by_cases lt:k.1<k.2
  · simp [sign,lt,not_lt.mpr lt.le]
  · have rev : k.2<k.1 := lt_of_le_of_ne (le_of_not_gt lt) ne.symm
    simp [sign,lt,rev]

theorem atom_exchange (k x : A×A) : atom (R := R) k x.swap = sign k*atom k x := by
  by_cases diag:k.swap=k
  · simp [atom,Prod.swap_eq_iff_eq_swap,diag,sign_diag diag]
  · by_cases eq:x=k
    · subst x; simp [atom,diag]
    · by_cases other : x=k.swap
      · subst x; simp [atom,diag,sign_sq]
      · simp [atom,Prod.swap_eq_iff_eq_swap,eq,other]

variable [Fintype A]

theorem site_complete (u v : A×A) :
    ∑ k, (atom k u : ℚ)*(atom k v/normSq k) = if u=v then 1 else 0 := by
  classical
  let term (k : A×A) := (atom k u : ℚ)*(atom k v/normSq k)
  have vanish {k : A×A} (h₁ : k≠u) (h₂ : k≠u.swap) : term k=0 := by
    have h' : u≠k.swap := fun e => h₂ (Prod.swap_eq_iff_eq_swap.mp e.symm)
    simp [term,atom,Ne.symm h₁,h']
  change (∑ k,term k)=_
  by_cases diag : u.swap=u
  · rw [Finset.sum_eq_single u (fun k _ hu => vanish hu (by simpa [diag] using hu)) (by simp)]
    by_cases hv : u=v
    · subst v; simp [term,atom,normSq,diag]
    · simp [term,atom,normSq,diag,hv,Ne.symm hv]
  · have hsum : (∑ k, term k)=term u+term u.swap := by
      calc
        _ = ∑ k∈({u,u.swap} : Finset (A×A)), term k := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
          exact vanish hk.1 hk.2
        _ = _ := by simp [Ne.symm diag]
    rw [hsum]
    by_cases hv : v=u
    · subst v
      simp [term,atom,normSq,diag,Ne.symm diag,div_eq_mul_inv]
      have hh := sign_sq (R := ℚ) u.swap
      rw [←mul_assoc,hh]; norm_num
    · by_cases hswap : v=u.swap
      · subst v
        simp [term,atom,normSq,diag,Ne.symm diag,sign_swap diag]
        ring
      · simp [term,atom,normSq,diag,Ne.symm diag,hv,Ne.symm hv,hswap]

variable [Fintype T]

def character (k x:T→A×A) : R := ∏ t, atom (k t) (x t)

def dual (k x:T→A×A) : ℚ := ∏ t, atom (k t) (x t)/normSq (k t)

omit [Fintype A] in
theorem dual_eq (k x:T→A×A) : dual k x=character k x/(∏ t,normSq (k t)) := by
  simp [dual,character,Finset.prod_div_distrib]

theorem basis_complete [DecidableEq T] (u v:T→A×A) :
    (∑ k,character k u*dual k v)=if u=v then 1 else 0 := by
  classical
  calc
    _ = ∑ k : T→A×A, ∏ t:T, atom (k t) (u t)*(atom (k t) (v t)/normSq (k t)) := by
      simp only [character,dual,Finset.prod_mul_distrib]
    _ = ∏ t:T, ∑ k:A×A, atom k (u t)*(atom k (v t)/normSq k) := (Fintype.prod_sum (fun t (k:A×A) => atom k (u t)*(atom k (v t)/normSq k))).symm
    _ = _ := by simp only [site_complete,Fintype.prod_boole,←funext_iff]

theorem basis_expansion [DecidableEq T] (x:(T→A×A)→ℚ) :
    x=∑ k:T→A×A, (∑ v,dual k v*x v) • character k := by
  classical
  funext u
  symm
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v, (∑ k, character k u*dual k v)*x v := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [basis_complete,ite_mul]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.atom_exchange
#print axioms Paper7.MainLayout.site_complete
#print axioms Paper7.MainLayout.basis_expansion
