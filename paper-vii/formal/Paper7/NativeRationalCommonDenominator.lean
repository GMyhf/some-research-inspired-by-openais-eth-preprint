import Paper7.NativeRationalScaledHeight
import Mathlib.Data.Fintype.BigOperators

namespace Paper7.NativeRational
open scoped BigOperators

theorem product_denominator {I:Type*} (s:Finset I) (q:I→ℚ):
    (s.prod q).den∣s.prod (fun i=>(q i).den):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left (q i).den ih)

theorem sum_denominator {I:Type*} (s:Finset I) (q:I→ℚ) (D:ℕ)
    (local_:∀i∈s,(q i).den∣D):(s.sum q).den∣D:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
      (local_ i (Finset.mem_insert_self ..)) (ih (fun j hj=>local_ j (Finset.mem_insert_of_mem hj))))

noncomputable def commonDen (deg:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ):ℕ:=
  ∏i,∏a,(q i a).den

theorem commonDen_positive (deg:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ):
    0<commonDen deg q:=by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun a _=>(q i a).den_pos)

theorem original_denominator (deg:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ)
    (port:(i:Fin v)→(Fin M→Bool)→(Fin (deg i)→Bool)):
    (∑s:Fin M→Bool,∏i,q i (port i s)).den∣commonDen deg q:=by
  classical
  apply sum_denominator
  intro s _
  apply (product_denominator Finset.univ (fun i=>q i (port i s))).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact Finset.dvd_prod_of_mem (fun a=>(q i a).den) (Finset.mem_univ (port i s))

theorem commonDen_height (deg b:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ)
    (db:∀i a,(q i a).den≤2^(b i)):
    commonDen deg q≤2^(∑i,2^(deg i)*b i):=by
  classical
  rw [commonDen,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
  intro i _
  calc
    (∏a,(q i a).den)≤∏_a:Fin (deg i)→Bool,2^(b i):=
      Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun a _=>db i a)
    _=2^(2^(deg i)*b i):=by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,←pow_mul]
      rw [Nat.mul_comm]

theorem commonDen_degree_height (deg b:Fin v→ℕ) (q:(i:Fin v)→(Fin (deg i)→Bool)→ℚ) (δ:ℕ)
    (degree:∀i,deg i≤δ) (db:∀i a,(q i a).den≤2^(b i)):
    commonDen deg q≤2^((2^δ)*(∑i,b i)):=by
  apply (commonDen_height deg b q db).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_right (b i) (Nat.pow_le_pow_right (by decide) (degree i)))

end Paper7.NativeRational
#print axioms Paper7.NativeRational.original_denominator
#print axioms Paper7.NativeRational.commonDen_degree_height
