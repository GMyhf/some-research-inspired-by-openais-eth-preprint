import Paper7.GlobalTaylorBudget
import Paper7.NativeEuclidDepth
import Paper7.NativeBinaryIntegerCodec

/-! The uncancelled integer pair for each actual origin operation, its
temporary width, and the exact signed gcd quotients producing its public
binary constant. The Euclidean loop is bounded independently of its data. -/
namespace Paper7.GlobalTaylor.ScalarBits
open SharedCircuit NativeRational
variable {I:Type}

def plus (x y:ℚ):ℤ×ℤ:=(x.num*y.den+y.num*x.den,(x.den:ℤ)*y.den)
def minus (x y:ℚ):ℤ×ℤ:=(x.num*y.den-y.num*x.den,(x.den:ℤ)*y.den)
def times (x y:ℚ):ℤ×ℤ:=(x.num*y.num,(x.den:ℤ)*y.den)
def inverse (x:ℚ):ℤ×ℤ:=(x.den,x.num)
def raw {n:ℕ} (old:Fin n→ℚ):Gate I n→ℤ×ℤ
  | .add a b=>plus (a.value 0 old) (b.value 0 old)
  | .sub a b=>minus (a.value 0 old) (b.value 0 old)
  | .mul a b=>times (a.value 0 old) (b.value 0 old)
  | .inv a=>inverse (a.value 0 old)
def scalar (u:ℤ×ℤ):ℚ:=Rat.divInt u.1 u.2

theorem plus_value (x y:ℚ):scalar (plus x y)=x+y:=by
  have h:=Rat.divInt_add_divInt x.num y.num (d₁:=(x.den:ℤ)) (d₂:=(y.den:ℤ)) (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)
  simpa [scalar,plus,Rat.num_divInt_den,mul_comm] using h.symm

theorem minus_value (x y:ℚ):scalar (minus x y)=x-y:=by
  have h:=Rat.divInt_sub_divInt x.num y.num (d₁:=(x.den:ℤ)) (d₂:=(y.den:ℤ)) (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)
  simpa [scalar,minus,Rat.num_divInt_den,mul_comm] using h.symm

theorem times_value (x y:ℚ):scalar (times x y)=x*y:=by
  have h:=@Rat.divInt_mul_divInt x.num y.num (x.den:ℤ) (y.den:ℤ)
  simpa [scalar,times,Rat.num_divInt_den] using h.symm

theorem inverse_value (x:ℚ):scalar (inverse x)=x⁻¹:=by
  simpa [scalar,inverse,Rat.num_divInt_den] using (Rat.inv_divInt x.num (x.den:ℤ)).symm

theorem raw_value {n:ℕ} (v:Fin n→ℚ) (g:Gate I n):scalar (raw v g)=value 0 v g:=by
  cases g with
  | add a b=>exact plus_value ..
  | sub a b=>exact minus_value ..
  | mul a b=>exact times_value ..
  | inv a=>exact inverse_value ..

theorem raw_bounds {n:ℕ} (v:Fin n→ℚ) (g:Gate I n) (B:ℕ)
    (small:∀t∈observed v g,t.num.natAbs≤2^B ∧ t.den≤2^B):
    (raw v g).1.natAbs<2^(2*B+2) ∧ (raw v g).2.natAbs<2^(2*B+2):=by
  let P:=2^B
  have hP:0<P:=Nat.two_pow_pos _
  have pow_:2^(2*B+2)=4*(P*P):=by dsimp [P];rw [pow_add,two_mul,pow_add];ring
  rw [pow_]
  have mag (x y:ℤ) (hx:x.natAbs≤P) (hy:y.natAbs≤P):(x*y).natAbs≤P*P:=by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul hx hy
  cases g with
  | add a b|sub a b|mul a b=>
    let x:=a.value 0 v;let y:=b.value 0 v
    have sx:x.num.natAbs≤P ∧ x.den≤P:=small _ (by simp [observed,x])
    have sy:y.num.natAbs≤P ∧ y.den≤P:=small _ (by simp [observed,y])
    have ax:=mag x.num (y.den:ℤ) sx.1 sy.2
    have ay:=mag y.num (x.den:ℤ) sy.1 sx.2
    have dd:=mag (x.den:ℤ) (y.den:ℤ) sx.2 sy.2
    have nn:=mag x.num y.num sx.1 sy.1
    have pp:0<P*P:=Nat.mul_pos hP hP
    have D':((x.den:ℤ)*y.den).natAbs<4*(P*P):=by omega
    first
    | apply And.intro _ D';change (x.num*y.den+y.num*x.den).natAbs<_
      exact (Int.natAbs_add_le ..).trans_lt (by omega)
    | apply And.intro _ D';change (x.num*y.den-y.num*x.den).natAbs<_
      rw [sub_eq_add_neg];apply (Int.natAbs_add_le ..).trans_lt;rw [Int.natAbs_neg];omega
    | exact ⟨by change (x.num*y.num).natAbs<_;omega,D'⟩
  | inv a=>
    let x:=a.value 0 v
    have sx:x.num.natAbs≤P ∧ x.den≤P:=small _ (by simp [observed,x])
    have sq:P≤P*P:=Nat.le_mul_of_pos_right P hP
    change x.den<4*(P*P) ∧ x.num.natAbs<4*(P*P);omega

def gcdLoop (w a b:ℕ):ℕ:=(euclidRun a b (2*w)).1
theorem gcdLoop_correct (w a b:ℕ) (fit:b<2^w):gcdLoop w a b=a.gcd b:=by
  have step (z:ℕ×ℕ):(euclidStep z).1.gcd (euclidStep z).2=z.1.gcd z.2:=by
    rcases z with ⟨x,y⟩;by_cases h:y=0
    · simp [euclidStep,h]
    · simp only [euclidStep,if_neg h];rw [Nat.gcd_comm y,Nat.gcd_comm x,Nat.gcd_rec y x]
  have inv (j:ℕ):(euclidRun a b j).1.gcd (euclidRun a b j).2=a.gcd b:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [euclidRun,Function.iterate_succ_apply'];exact (step _).trans ih
  have h:=inv (2*w);rw [depth_bound w a b fit,Nat.gcd_zero_right] at h;exact h

def reduced (w:ℕ) (u:ℤ×ℤ):ℤ×ℕ:=
  let g:=gcdLoop w u.2.natAbs u.1.natAbs
  (u.2.sign*u.1/(g:ℤ),if u.2=0 then 1 else u.2.natAbs/g)
theorem reduced_correct (w:ℕ) (u:ℤ×ℤ) (small:u.1.natAbs<2^w):
    reduced w u=((scalar u).num,(scalar u).den):=by
  unfold reduced scalar;rw [gcdLoop_correct _ _ _ small,Rat.num_divInt,Rat.den_divInt]
  rfl

def bits (u:ℤ×ℕ):Bool×List Bool×List Bool:=
    (NativeJetInteger.sign u.1,NativeJetBinaryPower.binary u.1.natAbs,NativeJetBinaryPower.binary u.2)
theorem bits_correct (u:ℤ×ℕ):
    NativeJetInteger.integer (bits u).1 (bits u).2.1=u.1 ∧ NativeJetBinaryPower.exponent (bits u).2.2=u.2:=by
  exact ⟨NativeJetInteger.canonical _,NativeJetBinaryPower.binary_value _⟩

end Paper7.GlobalTaylor.ScalarBits
#print axioms Paper7.GlobalTaylor.ScalarBits.reduced_correct
#print axioms Paper7.GlobalTaylor.ScalarBits.raw_bounds
