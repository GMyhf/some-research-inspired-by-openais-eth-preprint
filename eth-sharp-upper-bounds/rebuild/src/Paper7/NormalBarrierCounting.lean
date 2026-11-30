import Paper7.NormalBarrierLearning
import Mathlib.Tactic.FinCases

/-! Exact integer counting and binary Ax divisibility from square-free
ANF terms. The formula enumerates nonempty subfamilies of recovered
monomials and counts all assignments outside their actual unions. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
variable {V:Type*} [DecidableEq V] [Fintype V]

def binaryValue (T:Finset (Finset V)) (D:Finset V) : ZMod 2 := moment T (fun _ => 1) D

def unionOf (J:Finset (Finset V)) := J.biUnion id

def code (z:ZMod 2) : ℤ := z.val

theorem code_sum_bit (a b:ZMod 2) : 1-2*code (a+b)=(1-2*code a)*(1-2*code b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem code_if (p:Prop) [Decidable p] : code (if p then 1 else 0)=if p then 1 else 0 := by
  by_cases h:p
  · rw [if_pos h,if_pos h]; decide
  · rw [if_neg h,if_neg h]; decide

theorem code_one_iff (z:ZMod 2) : code z=if z≠0 then 1 else 0 := by fin_cases z <;> decide

omit [Fintype V] in
theorem bit_expansion (T:Finset (Finset V)) (D:Finset V) :
    code (binaryValue T D)=∑J∈T.powerset.erase ∅,(-2:ℤ)^(J.card-1)*(if Disjoint (unionOf J) D then 1 else 0) := by
  classical
  let on (a:Finset V) : ℤ := if Disjoint a D then 1 else 0
  have sign (S:Finset (Finset V)) : 1-2*code (binaryValue S D)=∏a∈S,(1+(-2)*on a) := by
    induction S using Finset.induction_on with
    | empty => simp [binaryValue,moment,code]
    | @insert a S fresh ih =>
      simp only [binaryValue,moment,Finset.sum_insert fresh] at ih ⊢
      rw [code_sum_bit,Finset.prod_insert fresh,←ih,code_if]
      dsimp [on]; ring
  have ex := sign T
  rw [Finset.prod_one_add] at ex
  have mon (J:Finset (Finset V)) : (∏x∈J, (-2)*on x)=(-2:ℤ)^J.card*(if Disjoint (unionOf J) D then 1 else 0) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    unfold on
    rw [Finset.prod_boole]
    have dis : Disjoint (unionOf J) D ↔ ∀A∈J,Disjoint A D := by
      simp only [unionOf,Finset.disjoint_left,Finset.mem_biUnion,Function.id_def]
      constructor
      · intro h A a i b; exact h (by exact ⟨A,a,b⟩)
      · rintro h i ⟨A,a,b⟩; exact h A a b
    simp only [dis]
  simp_rw [mon] at ex
  rw [←Finset.sum_erase_add _ _ (Finset.empty_mem_powerset T)] at ex
  simp only [Finset.card_empty,pow_zero,unionOf,Finset.biUnion_empty] at ex
  have fact : (∑J∈T.powerset.erase ∅,(-2:ℤ)^J.card*(if Disjoint (unionOf J) D then 1 else 0))=
      (-2)*(∑J∈T.powerset.erase ∅,(-2:ℤ)^(J.card-1)*(if Disjoint (unionOf J) D then 1 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J h
    have p := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase h))
    have j : J.card-1+1=J.card := by omega
    rw [show (-2:ℤ)^J.card=(-2)*(-2)^(J.card-1) by rw [←pow_succ',j]]
    ring
  change (1:ℤ)-2*code (binaryValue T D)=(∑J∈T.powerset.erase ∅,(-2:ℤ)^J.card*(if Disjoint (unionOf J) D then 1 else 0))+1 at ex
  rw [fact] at ex
  omega

def trueCount (T:Finset (Finset V)) := (Finset.univ.filter (fun D => binaryValue T D≠0)).card

def sumCount (T:Finset (Finset V)) : ℤ :=
  ∑J∈T.powerset.erase ∅,(-2:ℤ)^(J.card-1)*2^(Fintype.card V-(unionOf J).card)

theorem count_expansion (T:Finset (Finset V)) : (trueCount T:ℤ)=sumCount T := by
  have terms (A:Finset V) : (∑D:Finset V,(if Disjoint A D then 1 else 0:ℤ))=2^(Fintype.card V-A.card) := by
    rw [←Finset.sum_filter]
    have eq : (Finset.univ.filter (fun D:Finset V => Disjoint A D))=Aᶜ.powerset := by
      ext D
      simp [Finset.subset_compl_iff_disjoint_left]
    simp [eq,Finset.card_compl]
  change ((Finset.univ.filter (fun D => binaryValue T D≠0)).card:ℤ)=_
  calc
    _ = ∑D:Finset V,code (binaryValue T D) := by
      simp only [code_one_iff,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = ∑D:Finset V,∑J∈T.powerset.erase ∅,(-2:ℤ)^(J.card-1)*(if Disjoint (unionOf J) D then 1 else 0) := by
      simp_rw [bit_expansion]
    _ = _ := by rw [Finset.sum_comm]; unfold sumCount; simp_rw [←Finset.mul_sum,terms]

omit [Fintype V] in
theorem union_bound (d:ℕ) (J:Finset (Finset V)) (size:∀A∈J,A.card≤d) : (unionOf J).card≤d*J.card := by
  have h := Finset.card_biUnion_le (s := J) (t := id)
  apply h.trans
  apply (Finset.sum_le_sum (fun A a => size A a)).trans_eq
  simp [Nat.mul_comm]

theorem ax_exponent (w d j u:ℕ) (dp:0<d) (jp:0<j) (ws:u≤w) (us:u≤d*j) : (w-1)/d≤j-1+(w-u) := by
  have bound : w≤d*(j+(w-u)) := by
    have h := Nat.mul_le_mul_right (w-u) dp
    nlinarith only [us,ws,h,Nat.sub_add_cancel ws]
  by_cases zero:w=0
  · simp [zero]
  · have small := (Nat.div_lt_iff_lt_mul dp).mpr (show w-1<(j+(w-u))*d by nlinarith only [bound,Nat.sub_add_cancel (by omega : 1≤w)])
    omega

theorem ax_divides (T:Finset (Finset V)) (d:ℕ) (dp:0<d) (width:∀A∈T,A.card≤d) :
    (2:ℤ)^((Fintype.card V-1)/d)∣(trueCount T:ℤ) := by
  rw [count_expansion,sumCount]
  apply Finset.dvd_sum
  intro J h
  have mem := Finset.mem_erase.mp h
  have am := Finset.mem_powerset.mp mem.2
  have jp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr mem.1)
  have exp := ax_exponent (Fintype.card V) d J.card (unionOf J).card dp jp (Finset.card_le_univ _)
    (union_bound d J (fun A hA => width A (am hA)))
  apply (pow_dvd_pow (2:ℤ) exp).trans
  rw [pow_add]
  exact mul_dvd_mul (by rw [neg_pow]; exact dvd_mul_left _ _) dvd_rfl

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.count_expansion
#print axioms Paper7.NormalBarrier.ax_divides
