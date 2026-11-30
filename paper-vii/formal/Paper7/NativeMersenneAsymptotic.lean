import Paper7.NativeMersenneScaled

/-! Explicit constants at the actual root scale and matching size.
The lower exponent is M divided by a constant times sqrt(log₂ M). -/
namespace Paper7.NativeMersenne.Scale
open FinitePrecision NativePackets

theorem exponent_sandwich (s:ℕ):
    edges s≤132*sq s*(chosen s*k s) ∧ chosen s*(3*k s-1)*sq s≤edges s:=by
  have side_:= (scaled s).2.2.1;have edge:= (balanced_size s).2
  have pk:0<k s:=by have p: a s+2≤k s:=(scaled s).2.1;omega
  rw [edge,chosen,side_]
  have bound:=Nat.mul_le_mul_left (blocks s*sq s) (show 1≤k s from pk)
  have upper:3*k s-1≤3*k s:=Nat.sub_le .. 
  constructor
  · nlinarith only [bound,Nat.zero_le (blocks s*sq s*k s)]
  · have q:=Nat.mul_le_mul_left (63*blocks s) upper
    nlinarith only [Nat.mul_le_mul_right (sq s) q,Nat.zero_le (blocks s*sq s*k s),Nat.zero_le (blocks s*sq s)]

theorem square_log (s:ℕ):
    Nat.log 2 (edges s)=rootLog s ∧
      362*sq s≤Nat.sqrt (Nat.log 2 (edges s)) ∧ Nat.sqrt (Nat.log 2 (edges s))≤363*sq s:=by
  have log_:Nat.log 2 (edges s)=rootLog s:=by simp [edges]
  rw [log_];refine ⟨rfl,?_,?_⟩
  · apply Nat.le_sqrt.mpr
    change (362*sq s)*(362*sq s)≤131072*(sq s)^2;nlinarith only [Nat.zero_le ((sq s)^2)]
  · apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    change 131072*(sq s)^2<(363*sq s+1)*(363*sq s+1)
    nlinarith only [Nat.zero_le ((sq s)^2),Nat.zero_le (sq s)]

theorem is_maximum (s i:ℕ) (next:2^i-1≤side s/(64*sq s)):
    2^i-1≤k s:=by
  have eq_:= (scaled s).2.2.1
  have p:0<64*sq s:=by dsimp only [sq];positivity
  rw [eq_,Nat.mul_div_cancel_left _ p] at next
  by_contra! higher
  have js:j s < i :=by
    by_contra! not_;have e:=Nat.pow_le_pow_right (by decide:1≤2) not_;unfold k at higher;omega
  have v:=Nat.pow_le_pow_right (by decide:0<2) (show j s+1 ≤ i by omega)
  rw [pow_succ] at v;unfold k at *;have large:2≤2^j s:=by
    have g:=growth s;have val:= (scaled s).2.1;unfold k at val;omega
  omega

theorem same_scale (s p:ℕ):
    let k:=k s;let P:=chosen s;let w:=width s p;let j:=j s;let a:=a s;let t:=rootPoint a
    (∀β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t (evenBank P j a) (oddBank P a) β≠0) ∧
    2^(edges s/(132*sq s))≤Fintype.card (Fin P→AddressOf (Fin (2*k)) k) ∧
    Fintype.card (Fin P→AddressOf (Fin (2*k)) k)≤2^(edges s/sq s) ∧
    (∑β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t (evenBank P j a) (oddBank P a) β)=
      total (Word w) j (origin a) t (evenBank P j a) (oddBank P a) ∧
    (∑β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t (evenBank P j a) (oddBank P a) β)≠0:=by
  have aa:0<a s:=by dsimp [a,u,sq];positivity
  obtain ⟨_,survives,⟨_,lower,upper⟩,sum_,nz⟩:=original_root (chosen s) (j s) (a s) (width s p) aa (scaled s).2.2.2 (scaled s).2.1 (fits s p)
  have ps:0<sq s:=Nat.two_pow_pos _
  obtain ⟨low,high⟩:=exponent_sandwich s
  have l:edges s/(132*sq s)≤chosen s*k s:=Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm (132*sq s)] using low)
  have u:chosen s*(3*k s-1)≤edges s/sq s:=(Nat.le_div_iff_mul_le ps).mpr high
  exact ⟨survives,(Nat.pow_le_pow_right (by decide:1≤2) l).trans lower,upper.trans (Nat.pow_le_pow_right (by decide:1≤2) u),sum_,nz⟩

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.same_scale
