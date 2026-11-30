import Paper7.AlgebraDyadicHistogram
import Paper7.AlgebraTaperedMesh

/-! Quantitative denominator loss of the actual tapered Hermite
origin multiplier with the source local scale D=L/2^i. -/

namespace Paper7.NativeLoss

open NativeCauchy NativePole NativeHistogram FinitePrecision Finset
open scoped BigOperators

variable {m : ℕ}

theorem level_symm (o t : Word m) : level o t=level t o := by
  change padicValNat 2 (gap o t).natAbs=padicValNat 2 (gap t o).natAbs
  rw [show gap o t= -gap t o from by simp [gap],Int.natAbs_neg]

theorem ultrametric {o t q : Word m} (a:o≠t) (b:o≠q) (c:t≠q)
    (h:level o t≠level o q) : level t q=min (level o t) (level o q) := by
  have add : (gap t q:ℚ)=(gap t o:ℚ)+(gap o q:ℚ) := by
    exact_mod_cast (show gap t q=gap t o+gap o q from by simp [gap])
  have en {a b:Word m} (h:a≠b) : (gap a b:ℚ)≠0 := by exact_mod_cast gap_ne h
  have et : (level t o:ℤ)≠(level o q:ℤ) := by rw [level_symm t o];exact_mod_cast h
  have v := padicValRat.add_eq_min (p:=2) (add ▸ en c) (en a.symm) (en b)
    (by simpa only [padicValRat.of_int] using et)
  rw [←add] at v
  simp only [padicValRat.of_int] at v
  change (level t q:ℤ)=min (level t o:ℤ) (level o q:ℤ) at v
  rw [level_symm t o] at v
  omega

theorem local_cost (o t q : Word m) (a:o≠t) (b:o≠q) (c:t≠q) (h u : ℕ) :
    -((h*(level o q-level o t)^2:ℕ):ℤ)≤
      ((taper o h u q:ℤ)-(taper o h u t:ℤ))*((level o q:ℤ)-(level t q:ℤ)) := by
  rcases lt_trichotomy (level o q) (level o t) with low|same|high
  · rw [ultrametric a b c low.ne',min_eq_right low.le,Nat.sub_eq_zero_of_le low.le]
    simp
  · simp only [taper,same,sub_self];simp
  · rw [ultrametric a b c high.ne,min_eq_left high.le]
    let j := level o q-level o t
    have jval : (j:ℤ)=(level o q:ℤ)-(level o t:ℤ) := by exact_mod_cast Nat.cast_sub high.le
    have lip : u-level o t≤(u-level o q)+j := by dsimp [j];omega
    have scaled := Nat.mul_le_mul_left h lip
    rw [Nat.mul_add] at scaled
    have lo : -((h:ℤ)*j)≤(taper o h u q:ℤ)-(taper o h u t:ℤ) := by
      have e : (h*(u-level o t):ℕ)≤h*(u-level o q)+h*j := scaled
      have z : ((h*(u-level o t):ℕ):ℤ)≤((h*(u-level o q)+h*j:ℕ):ℤ) := by exact_mod_cast e
      dsimp [taper];push_cast at z ⊢;omega
    have mul := mul_le_mul_of_nonneg_right lo (show (0:ℤ)≤j from by positivity)
    rw [←jval]
    change -((h*j^2:ℕ):ℤ)≤_
    push_cast
    nlinarith only [mul]

theorem origin_lower (o t : Word m) (a:o≠t) (h u : ℕ) :
    -((3*h*2^(m-level o t):ℕ):ℤ)≤padicValRat 2 (originMultiplier o t h u) := by
  let T := punctured o t
  have neq (q:Word m)(hq:q∈T) : o≠q ∧ t≠q := ⟨Ne.symm (mem_erase.mp (mem_erase.mp hq).2).1,Ne.symm (mem_erase.mp hq).1⟩
  have c := sum_le_sum (s:=T) (fun q hq=>local_cost o t q a (neq q hq).1 (neq q hq).2 h u)
  have eq : (∑q∈T,((taper o h u q:ℤ)-(taper o h u t:ℤ))*((level o q:ℤ)-(level t q:ℤ)))=
      padicValRat 2 (originMultiplier o t h u) := by
    simp_rw [sub_mul];rw [sum_sub_distrib,←mul_sum,show (∑q∈T,((level o q:ℤ)-(level t q:ℤ)))=0 from reference o t a,
      mul_zero,sub_zero,origin_valuation]
  rw [eq] at c
  apply le_trans _ c
  rw [sum_neg_distrib,neg_le_neg_iff,←Nat.cast_sum,←mul_sum]
  have ss := square_moment o T (fun q hq=>(neq q hq).1) _ (level_lt a).le
  exact_mod_cast (Nat.mul_le_mul_left h ss).trans_eq (by ring)

theorem source_lower {a u : ℕ} (t : NativeMesh.Points a u) (h : ℕ) :
    -((6*h*(2^a/2^(level (NativePackets.origin a) t.val)):ℕ):ℤ)≤
      padicValRat 2 (originMultiplier (NativePackets.origin a) t.val h u) := by
  let i:=level (NativePackets.origin a) t.val
  have hi : i≤a := by have h:=level_lt t.property.1.symm;omega
  have div : 2^a/2^i=2^(a-i) := Nat.pow_div hi (by decide)
  have eq : 3*h*2^((a+1)-i)=6*h*(2^a/2^i) := by
    rw [div,show a+1-i=(a-i)+1 from by omega,pow_succ];ring
  have low:=origin_lower _ _ t.property.1.symm h u
  change -((6*h*(2^a/2^i):ℕ):ℤ)≤_;rw [←eq];exact low

#print axioms ultrametric
#print axioms local_cost
#print axioms origin_lower
#print axioms source_lower

end Paper7.NativeLoss
