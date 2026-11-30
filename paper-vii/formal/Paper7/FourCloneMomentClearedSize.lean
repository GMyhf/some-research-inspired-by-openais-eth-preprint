import Paper7.FourCloneMomentChildPrice

/-! Integer height of an odd-denominator-cleared distinguished
derivative term. The volume budget bounds the product of all
matched ports together. The remaining one-packet factors fit
inside one further linear block of precision at the printed scale. -/
namespace Paper7.FourCloneMoment.ClearedSize
open CNF OriginalFile NativePhysicalSlots.Packing
open scoped BigOperators
variable {I:Type} [Fintype I]
def oddDenominator (gap:I→ℕ) (b:ℕ):ℕ:=∏i,(gap i)^(b+1)
theorem clears (gap:I→ℕ) (b:ℕ) (i:I):(gap i)^(b+1)∣oddDenominator gap b:=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
theorem odd (gap:I→ℕ) (b:ℕ) (all_:∀i,Odd (gap i)):Odd (oddDenominator gap b):=by
  classical
  have h(s:Finset I):Odd (∏i∈s,(gap i)^(b+1)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s fresh ih=>rw [Finset.prod_insert fresh];exact (Odd.pow (n:=b+1) (all_ i)).mul ih
  exact h Finset.univ
theorem size (gap:I→ℕ) (L b:ℕ) (num:Fintype.card I≤L) (order:b+1≤L) (small:∀i,gap i≤2*L):
    oddDenominator gap b≤2^((L+1)*L^2):=by
  have base:2*L≤2^(L+1):=by rw [pow_succ];exact Nat.mul_le_mul (Nat.le_refl 2) Nat.lt_two_pow_self.le |>.trans_eq (Nat.mul_comm ..)
  have pj(i:I):gap i^(b+1)≤2^((L+1)*L):=by rw [pow_mul];exact (Nat.pow_le_pow_left ((small i).trans base) _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) order)
  unfold oddDenominator;apply (Finset.prod_le_prod' (s:=Finset.univ) (g:=fun _=>2^((L+1)*L)) (fun i _=>pj i)).trans
  rw [Finset.prod_const,Finset.card_univ,←pow_mul];apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ num).trans_eq (by ring)
def extra (L b U c:ℕ):ℕ:=U*L*L^(b+1)*(1+2*c)*c*(2*L)*2^b
theorem packet_extra (L b U c:ℕ) (positive:0<L) (order:b+1≤L) (den:U≤2^((L+1)*L^2)) (kern:c<2^(2*L)):
    extra L b U c≤2^(12*(L+1)^3):=by
  have left_:L≤2^L:=Nat.lt_two_pow_self.le
  have powers:L^(b+1)≤2^(L*L):=by rw [pow_mul];exact (Nat.pow_le_pow_left left_ _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) order)
  have weighted:1+2*c≤2^(2*L+2):=by rw [pow_add];norm_num;omega
  have twice:2*L≤2^(L+1):=by rw [pow_succ];omega
  have ord:2^b≤2^L:=Nat.pow_le_pow_right (by decide) (by omega)
  unfold extra
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul den left_) powers) weighted) kern.le) twice) ord).trans
  simp only [←pow_add];apply Nat.pow_le_pow_right (by decide);nlinarith
theorem original_error (a m:ℕ) (large:129024*(classes a)^2≤m):12*(2^a+1)^3≤m:=by
  let L:=2^a
  have pos:0<L:=by dsimp [L];positivity
  have former:classes a=L^12:=by rw [slots_number,←pow_mul];congr 1;omega
  rw [former] at large
  have high:L^3≤(L^12)^2:=by rw [←pow_mul L 12 2];exact Nat.pow_le_pow_right pos (by decide:3≤12*2)
  have scale:(L+1)^3≤(2*L)^3:=Nat.pow_le_pow_left (by omega) _
  have adjust:12*(L+1)^3≤96*L^3:=(Nat.mul_le_mul_left _ scale).trans_eq (by ring)
  exact adjust.trans ((Nat.mul_le_mul (by decide:96≤129024) high).trans large)
theorem complete (M L B b U c:ℕ) (vol:B*L≤3*M) (csize:c<2^(2*L)) (ords:b+1≤L)
    (den:U≤2^((L+1)*L^2)) (room:12*(L+1)^3≤M):
    2^M*(1+c)^B*extra L b U c≤2^(8*M):=by
  have port:(1+c)^B≤2^(6*M):=by
    have power:=Nat.pow_le_pow_left (show 1+c≤2^(2*L) by omega) B
    rw [←pow_mul] at power;exact power.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [vol]))
  have rest:extra L b U c≤2^M:=(packet_extra L b U c (by omega) ords den csize).trans (Nat.pow_le_pow_right (by decide) room)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ port) rest).trans_eq;rw [←pow_add,←pow_add];congr 1;omega
end Paper7.FourCloneMoment.ClearedSize
#print axioms Paper7.FourCloneMoment.ClearedSize.complete
