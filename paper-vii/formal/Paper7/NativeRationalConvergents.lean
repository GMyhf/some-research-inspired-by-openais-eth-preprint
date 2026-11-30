import Paper7.NativeEuclidDepth
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace Paper7.NativeRational

def convergent (a b:ℕ):ℕ→ℚ
  | 0=>(a/b:ℕ)
  | n+1=>(a/b:ℕ)+(convergent b (a%b) n)⁻¹

theorem zero_sides (n:ℕ): (∀a,convergent a 0 n=0) ∧ (∀b,convergent 0 b n=0):=by
  induction n with
  | zero=>simp [convergent]
  | succ n ih=>
    constructor
    · intro a
      simp only [convergent,Nat.div_zero,Nat.cast_zero,Nat.mod_zero,ih.2,inv_zero,add_zero]
    · intro b
      simp only [convergent,Nat.zero_div,Nat.cast_zero,Nat.zero_mod,ih.1,inv_zero,add_zero]

theorem real_convergent (a b n:ℕ):convergent a b n=((a:ℝ)/b).convergent n:=by
  induction n generalizing a b with
  | zero=>
    simp only [convergent,Real.convergent_zero,Int.floor_div_natCast,Int.floor_natCast,
      ←Int.natCast_ediv,Int.cast_natCast]
  | succ n ih=>
    rw [convergent,Real.convergent_succ,Int.floor_div_natCast,Int.floor_natCast,←Int.natCast_ediv,
      Int.cast_natCast,Int.fract_div_natCast_eq_div_natCast_mod,inv_div,ih]

theorem exact_remainder_zero (a b:ℕ) (zero:a%b=0) (n:ℕ):convergent a b n=(a:ℚ)/b:=by
  have quotient:(a/b:ℕ)=(a:ℚ)/b:=by
    by_cases bz:b=0
    · subst b;simp
    · have rel: a%b+b*(a/b)=a:=Nat.mod_add_div a b
      rw [zero,Nat.zero_add] at rel
      apply (eq_div_iff (by exact_mod_cast bz)).mpr
      have h:=congrArg (fun x:ℕ=>(x:ℚ)) rel
      simpa only [Nat.cast_mul,mul_comm] using h
  cases n with
  | zero=>exact quotient
  | succ n=>
    rw [convergent,zero,(zero_sides n).1,inv_zero,add_zero]
    exact quotient

theorem decomposition (a b:ℕ):
    (a/b:ℕ)+((b:ℚ)/((a%b:ℕ):ℚ))⁻¹=(a:ℚ)/b:=by
  rw [inv_div]
  by_cases bz:b=0
  · subst b;simp
  · have hb:(b:ℚ)≠0:=by exact_mod_cast bz
    apply (eq_div_iff hb).mpr
    rw [add_mul,div_mul_cancel₀ _ hb]
    have h:=congrArg (fun x:ℕ=>(x:ℚ)) (Nat.div_add_mod a b)
    simpa only [Nat.cast_add,Nat.cast_mul,mul_comm] using h

theorem eventual (a b n:ℕ) (stop:(euclidRun a b n).2=0) (k:ℕ) (large:n≤k):
    convergent a b k=(a:ℚ)/b:=by
  induction n generalizing a b k with
  | zero=>
    change b=0 at stop
    subst b
    simp only [(zero_sides k).1,Nat.cast_zero,div_zero]
  | succ n ih=>
    by_cases bz:b=0
    · subst b;simp only [(zero_sides k).1,Nat.cast_zero,div_zero]
    · have tail_:(euclidRun b (a%b) n).2=0:=by
        simpa only [euclidRun,Function.iterate_succ_apply,euclidStep,if_neg bz] using stop
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      rw [convergent,ih b (a%b) tail_ k (by omega),decomposition]

theorem bounded_convergents (P a b:ℕ) (small:b<2^P) (q:ℚ)
    (some:∃n,q=((a:ℝ)/b).convergent n):
    ∃n≤2*P,q=convergent a b n:=by
  obtain ⟨n,hn⟩:=some
  rw [←real_convergent] at hn
  by_cases within:n≤2*P
  · exact ⟨n,within,hn⟩
  · have stop:=depth_bound P a b small
    exact ⟨2*P,le_rfl,hn.trans ((eventual a b (2*P) stop n (by omega)).trans
      (eventual a b (2*P) stop (2*P) le_rfl).symm)⟩

end Paper7.NativeRational
#print axioms Paper7.NativeRational.real_convergent
