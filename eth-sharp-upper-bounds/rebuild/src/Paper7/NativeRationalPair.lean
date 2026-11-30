import Paper7.NativeRationalConvergents

namespace Paper7.NativeRational

def convStep (q:ℕ) (s:ℕ×ℕ):ℕ×ℕ:=if s.1=0 then (q,1) else (q*s.1+s.2,s.1)
def convPair (a b:ℕ):ℕ→ℕ×ℕ
  | 0=>(a/b,1)
  | n+1=>convStep (a/b) (convPair b (a%b) n)

theorem pair_positive (a b n:ℕ):0<(convPair a b n).2:=by
  induction n generalizing a b with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    simp only [convPair,convStep]
    split_ifs with h
    · exact Nat.zero_lt_one
    · omega

theorem pair_coprime (a b n:ℕ):(convPair a b n).1.Coprime (convPair a b n).2:=by
  induction n generalizing a b with
  | zero=>exact Nat.coprime_one_right _
  | succ n ih=>
    simp only [convPair,convStep]
    split_ifs
    · exact Nat.coprime_one_right _
    · dsimp only
      rw [Nat.add_comm,Nat.mul_comm,Nat.coprime_add_mul_left_left]
      exact (ih b (a%b)).symm

theorem pair_value (a b n:ℕ):((convPair a b n).1:ℚ)/(convPair a b n).2=convergent a b n:=by
  induction n generalizing a b with
  | zero=>simp only [convPair,Nat.cast_one,div_one,convergent]
  | succ n ih=>
    rw [convergent,←ih b (a%b)]
    simp only [convPair,convStep]
    split_ifs with h
    · simp only [h,Nat.cast_zero,zero_div,inv_zero,add_zero,Nat.cast_one,div_one]
    · have nz:((convPair b (a%b) n).1:ℚ)≠0:=by exact_mod_cast h
      rw [Nat.cast_add,Nat.cast_mul,inv_div,add_div,mul_div_cancel_right₀ _ nz]

theorem pair_size (a b m n:ℕ) (ab:a≤m) (bb:b≤m):
    (convPair a b n).1≤(m+2)^(n+1) ∧ (convPair a b n).2≤(m+2)^(n+1):=by
  induction n generalizing a b with
  | zero=>
    simp only [convPair,Nat.zero_add,pow_one]
    exact ⟨(Nat.div_le_self a b).trans (by omega),by omega⟩
  | succ n ih=>
    have bounds:=ih b (a%b) bb ((Nat.mod_le _ _).trans ab)
    have q:a/b≤m:=(Nat.div_le_self a b).trans ab
    have pos:1≤(m+2)^(n+1):=Nat.one_le_pow _ _ (by omega)
    simp only [convPair,convStep]
    split_ifs
    · constructor <;> rw [pow_succ] <;>nlinarith
    · constructor
      · rw [pow_succ]
        have h:=Nat.mul_le_mul q bounds.1
        nlinarith [bounds.2]
      · rw [pow_succ];nlinarith [bounds.1]

end Paper7.NativeRational
#print axioms Paper7.NativeRational.pair_value
#print axioms Paper7.NativeRational.pair_size
