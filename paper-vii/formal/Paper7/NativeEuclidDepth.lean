import Paper7.NativeRationalUnique

namespace Paper7.NativeRational

def euclidStep (s:ℕ×ℕ):ℕ×ℕ:=if s.2=0 then s else (s.2,s.1%s.2)
def euclidRun (a b n:ℕ):ℕ×ℕ:=(euclidStep^[n]) (a,b)

theorem remainder_half (a b:ℕ) (positive:0<b):2*(b%(a%b))<b ∨ a%b=0:=by
  by_cases zero:a%b=0
  · exact Or.inr zero
  · left
    have rp:0<a%b:=by omega
    have rb:=Nat.mod_lt a positive
    by_cases low:2*(a%b)≤b
    · have h:=Nat.mod_lt b rp
      omega
    · have large:b-a%b<a%b:=by omega
      rw [Nat.mod_eq_sub_mod rb.le,Nat.mod_eq_of_lt large]
      omega

theorem two_steps (a b:ℕ) (positive:0<b):
    2*(euclidRun a b 2).2<b:=by
  simp only [euclidRun,Function.iterate_succ_apply,Function.iterate_zero_apply,euclidStep,
    if_neg (Nat.ne_of_gt positive)]
  obtain h|h:=remainder_half a b positive
  · split_ifs with z
    · simp only [z,Nat.mul_zero];exact positive
    · exact h
  · simp only [h,if_true,Nat.mul_zero];exact positive

theorem zero_fixed (a n:ℕ):euclidRun a 0 n=(a,0):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [euclidRun,Function.iterate_succ_apply']
    change euclidStep (euclidRun a 0 n)=_
    rw [ih,euclidStep,if_pos rfl]

theorem depth_bound (P a b:ℕ) (small:b<2^P):(euclidRun a b (2*P)).2=0:=by
  induction P generalizing a b with
  | zero=>
    have bz:b=0:=by simpa using small
    subst b;rfl
  | succ P ih=>
    by_cases bz:b=0
    · subst b;rw [zero_fixed]
    · have half:=two_steps a b (by omega)
      rw [pow_succ] at small
      have next:(euclidRun a b 2).2<2^P:=by omega
      have h:=ih (euclidRun a b 2).1 (euclidRun a b 2).2 next
      rw [euclidRun] at h ⊢
      rw [show 2*(P+1)=2*P+2 by ring,Function.iterate_add_apply]
      exact h

end Paper7.NativeRational
#print axioms Paper7.NativeRational.depth_bound
