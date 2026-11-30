import Paper7.AlgebraPermissionUniversalAugmentedSize

/-! Source dimensions and precision at the actual linear scale, including
the empty old-edge list. -/
namespace Paper7.PermissionUniversalLinearRanges
open DefinitionalCNF CNFCloning PermissionUniversalAugmentedSize PermissionUniversalLinearSize PermissionUniversalSchedule
variable {V:Type} [Fintype V] (F:CNF V)

theorem ranges (n:ℕ) (many:n≤old F):
    degree_ n^2≤m F n ∧ 2*(length_ n*old F)≤m F n ∧ m1 F n≤m F n ∧
    Nat.clog 2 (m F n+s1 F n-m1 F n)=lm F n ∧
    m F n≤(3*(2^131072+2*constant))*(s0 F+13*(old F*n)+15*old F+2):=by
  by_cases positive:0<old F
  · exact actual F n positive many
  · have empty:old F=0:=by omega
    have n0:n=0:=by omega
    subst n
    have meas:=measurements F 0
    rw [empty] at meas
    simp only [zero_mul,mul_zero,add_zero] at meas
    have lo:=((bounds (s1 F 0) (m1 F 0)).1)
    have big:128≤2^(lm F 0-2):=by
      change 2^7≤2^(lm F 0-2);apply Nat.pow_le_pow_right (by decide);change 7≤exp _ _-2;omega
    have cap:100≤m F 0:=by change 100≤3*2^(lm F 0-2);omega
    have even_:2*(m1 F 0/2)=m1 F 0:=by rw [meas.2];decide
    have rate:=(prices (s1 F 0) (m1 F 0)).2.2.2
    refine ⟨?_,?_,?_,source_log _ _ even_,?_⟩
    · change 100≤m F 0;exact cap
    · rw [empty];simp
    · rw [meas.2];exact Nat.zero_le _
    · dsimp only [m,lm]
      simpa only [base,empty,zero_mul,mul_zero,meas.2,meas.1,add_zero] using rate

noncomputable abbrev span (n:ℕ):=width (s1 F n) (m1 F n)
noncomputable abbrev k (n:ℕ):=span F n-2
noncomputable abbrev b (n:ℕ):=copies (lm F n) (span F n)
noncomputable def precision (n p H dt:ℕ):=p+8*H*dt+8*m F n*(span F n+1)
theorem active (n p H dt:ℕ):8*m F n<precision F n p H dt:=by
  have lo:2≤span F n:=(powers _ _).1
  have pos:0<m F n:=by unfold m mass;positivity
  dsimp only [precision]
  nlinarith only [pos,Nat.mul_le_mul_left (m F n) lo,Nat.zero_le p,Nat.zero_le (8*H*dt)]

#print axioms ranges
#print axioms active
end Paper7.PermissionUniversalLinearRanges
