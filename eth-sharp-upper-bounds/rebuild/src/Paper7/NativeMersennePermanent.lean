import Paper7.NativeMersenneFactorials
import Paper7.NativeMersenneCosets

/-! The full permanent of a Mersenne-size matrix over any commutative
semiring agrees with k! up to a multiple of the next binary power,
for matrices of the form 1+2E. Repeated columns are allowed. -/
namespace Paper7.NativeMersenne
open Finset Matrix Equiv
open scoped BigOperators

theorem factorial_term (j r:ℕ) (positive:0<r) (bounded:r≤2^j-1):
    2^(order (2^j-1)+1)∣2^r*(2^j-1-r).factorial:=by
  have nz:2^r*(2^j-1-r).factorial≠0:=Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _)
  apply (padicValNat_dvd_iff_le nz).mpr
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _),padicValNat.pow r (by decide:2≠0),padicValNat.self (by decide:1<2),Nat.mul_one]
  exact perturbation j r positive bounded

def term {R:Type*} [CommSemiring R] (E:Fin k→Fin k→R) (I:Finset (Fin k)):R:=
  (2:R)^I.card*∑σ:Perm (Fin k),∏i∈I,E (σ i) i

theorem expansion {R:Type*} [CommSemiring R] (E:Fin k→Fin k→R):
    Matrix.permanent (of (fun i j=>1+2*E i j))=∑I:Finset (Fin k),term E I:=by
  classical
  rw [Matrix.permanent]
  have one (σ:Perm (Fin k)):(∏i,of (fun i j=>1+2*E i j) (σ i) i)=∑I:Finset (Fin k),(2:R)^I.card*∏i∈I,E (σ i) i:=by
    simp only [Matrix.of_apply]
    rw [Finset.prod_one_add];simp only [Finset.powerset_univ,Finset.prod_mul_distrib,Finset.prod_const]
  simp_rw [one];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro I _;rw [term,Finset.mul_sum]

theorem head_term {R:Type*} [CommSemiring R] (E:Fin k→Fin k→R):term E ∅=(k.factorial:R):=by
  simp [term,Fintype.card_perm]

theorem source_order {R:Type*} [CommSemiring R] (j:ℕ) (E:Fin (2^j-1)→Fin (2^j-1)→R):
    let k:=2^j-1;∃z:R,Matrix.permanent (of (fun i h=>1+2*E i h))=(k.factorial:R)+(2:R)^(order k+1)*z:=by
  classical
  let k:=2^j-1;let T:=univ.erase (∅:Finset (Fin k))
  have any_ (I:Finset (Fin k)) (hi:I∈T):(2:R)^(order k+1)∣term E I:=by
    have pos:0<I.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hi).1)
    have bound:I.card≤k:=by simpa only [Fintype.card_fin] using Finset.card_le_univ I
    obtain ⟨m,natEq⟩:=factorial_term j I.card pos bound
    obtain ⟨z,parts⟩:=restrictions I (fun i h=>E h i)
    rw [Fintype.card_fin] at parts
    refine ⟨(m:R)*z,?_⟩
    have cast: (2:R)^I.card*((k-I.card).factorial:R)=(2:R)^(order k+1)*(m:R):=by
      have cast_:=congrArg (fun z:ℕ=>(z:R)) natEq
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using cast_
    rw [term,parts,←mul_assoc,cast,mul_assoc]
  obtain ⟨z,eq⟩:=Finset.dvd_sum any_
  refine ⟨z,?_⟩;rw [expansion,←Finset.add_sum_erase _ _ (Finset.mem_univ (∅:Finset (Fin k))),head_term]
  exact congrArg ((k.factorial:R)+·) eq

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.source_order
