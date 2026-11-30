import Paper7.NormalBarrierBinaryModulusTrial
import Paper7.NormalBarrierBinaryModulusScan
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-! Uniform monic irreducible selection. The two index loops visit
binary words directly; checking a divisor runs proved binary long
division, and breaks immediately if the remainder vanishes. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier Polynomial QuotientRecovery QuotientRecovery.BinaryBasis
open scoped Polynomial

def word (d : ℕ) (i : Fin (2^d)) : Row d := packed (numbered d i)

theorem word_covers (d : ℕ) (v : Fin d → F) : ∃i,word d i=packed v :=
  ⟨(numbered d).symm v,congrArg packed ((numbered d).apply_symm_apply v)⟩

def oneTrial (p : Row k) (a : Row (d+1)) : Bool × ℕ :=
  let r := remainder a p
  (isZero r.1,r.2)

theorem trial_exact (p : Row k) (a : Row (d+1)) :
    ((oneTrial p a).1=true ↔ divisor a ∣ divisor p) ∧ (oneTrial p a).2=k+1 :=
  ⟨dividesWord_exact a p,(remainder_exact a p).2⟩

def atDegree (p : Row k) (j : ℕ) := scan (fun i => oneTrial p (word (j+1) i))

theorem no_atDegree (p : Row k) (j : ℕ) :
    (atDegree p j).hit=none ↔ ∀v : Fin (j+1) → F,¬divisor (packed v) ∣ divisor p := by
  rw [atDegree,scan_none]
  constructor
  · intro bad v div
    obtain ⟨i,repr⟩ := word_covers (j+1) v
    have h := bad i
    rw [repr] at h
    have yes := (trial_exact p (packed v)).1.mpr div
    rw [yes] at h
    contradiction
  · intro bad i
    apply Bool.eq_false_iff.mpr
    intro yes
    exact bad (numbered (j+1) i) ((trial_exact _ _).1.mp yes)

def smallDivisors (p : Row k) := scan (m:=k/2) (fun j =>
  let g := atDegree p j.val
  (g.hit.isSome,g.work))

theorem no_small (p : Row k) : (smallDivisors p).hit=none ↔
    ∀j : Fin (k/2), ∀v : Fin (j.val+1) → F,¬divisor (packed v) ∣ divisor p := by
  rw [smallDivisors,scan_none]
  simp only [Option.isSome_eq_false_iff,Option.isNone_iff_eq_none,no_atDegree]

def check (p : Row k) : Bool × ℕ :=
  let r := smallDivisors p
  (r.hit.isNone,r.work)

theorem check_exact (p : Row k) (positive : 0 < k) : (check p).1=true ↔ Irreducible (divisor p) := by
  have neq : divisor p≠1 := by
    intro eq
    have h := divisor_degree p
    rw [eq,natDegree_one] at h
    omega
  rw [check,Option.isNone_iff_eq_none,no_small,(divisor_monic p).irreducible_iff_lt_natDegree_lt neq]
  constructor
  · intro small g mon range
    rw [Finset.mem_Ioc,divisor_degree] at range
    let j : Fin (k/2) := ⟨g.natDegree-1,by omega⟩
    have deg : g.natDegree=j.val+1 := by dsimp [j]; omega
    have result := small j (fun i => g.coeff i.val)
    rwa [divisor_covers g mon deg] at result
  · intro small j v
    apply small _ (divisor_monic _)
    rw [Finset.mem_Ioc,divisor_degree,divisor_degree]
    exact ⟨Nat.zero_lt_succ _,j.isLt⟩

theorem exists_modulus (k : ℕ) (positive : 0 < k) : ∃v : Fin k → F,Irreducible (divisor (packed v)) := by
  let K := GaloisField 2 k
  obtain ⟨a,gen⟩ := Field.exists_primitive_element_of_finite_top F K
  have integral := IsIntegral.of_finite F a
  have dim := (Field.primitive_element_iff_minpoly_natDegree_eq F a).mp gen
  have rank : Module.finrank F K=k := GaloisField.finrank 2 positive.ne'
  rw [rank] at dim
  refine ⟨fun i => (minpoly F a).coeff i.val,?_⟩
  rw [divisor_covers (minpoly F a) (minpoly.monic integral) dim]
  exact minpoly.irreducible integral

def find (k : ℕ) := scan (fun i => check (word k i))

def selected (k : ℕ) : Row k :=
  match (find k).hit with
  | none => zeroWord k
  | some i => word k i

theorem selected_irreducible (k : ℕ) (positive : 0 < k) : Irreducible (divisor (selected k)) := by
  unfold selected
  cases eq : (find k).hit with
  | none =>
    have bad := (scan_none (fun i => check (word k i))).mp eq
    obtain ⟨v,irr⟩ := exists_modulus k positive
    obtain ⟨i,repr⟩ := word_covers k v
    have no := bad i
    rw [repr,(check_exact _ positive).mpr irr] at no
    contradiction
  | some i => exact (check_exact _ positive).mp (scan_some (fun j => check (word k j)) eq)

theorem one_degree_cost (p : Row k) (j : ℕ) :
    (atDegree p j).work≤2^(j+1)*(k+1) :=
  (scan_cost (fun i => oneTrial p (word (j+1) i)) (k+1) (fun _ => (trial_exact ..).2.le)).2

theorem check_cost (p : Row k) : (check p).2≤(k/2)*(2^(k/2)*(k+1)) := by
  apply (scan_cost _ _ _).2
  intro j
  exact (one_degree_cost p j.val).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) j.isLt))

theorem search_cost (k : ℕ) : (find k).calls≤2^k ∧
    (find k).work≤2^k*((k/2)*(2^(k/2)*(k+1))) :=
  scan_cost _ _ (fun i => check_cost (word k i))

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.selected_irreducible
#print axioms Paper7.NormalBarrier.BinaryModulus.search_cost
