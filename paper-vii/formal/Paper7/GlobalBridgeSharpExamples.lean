import Paper7.PowerCircuit
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic

/-! The finite-precision examples have tiny fixed gate lists. The odd
solution of the second system lifts by an explicit toggle, whereas the
real square equation has no solution. -/
noncomputable section
namespace Paper7.GlobalBridge.Sharp
open TreeDescent HomogeneousCompilation

def pow2 : ℕ→Circuit ℤ Unit Unit
  | 0=>.wiring (fun _=>.inr 2)
  | s+1=>.seq (pow2 s) (.gate .mul (.inl ()) (.inl ()))
def capped (s:ℕ):Circuit ℤ Unit Unit:=
  .seq (.par (.wiring (fun i=>.inl i)) (.seq (pow2 s) (.gate .add (.inr 1) (.inl ()))))
    (.gate .mul (.inl (.inl ())) (.inl (.inr ())))
theorem steps (s:ℕ):(pow2 s).gates=s:=by induction s with|zero=>rfl|succ s ih=>simp [pow2,Circuit.gates,ih]
theorem gates (s:ℕ):(capped s).gates=s+2:=by simp [capped,Circuit.gates,steps]
theorem pow_value {R:Type} [CommRing R] (s:ℕ) (x:Unit→R):
    (pow2 s).evalMap (Int.castRingHom R) x ()=(2:R)^(2^s):=by
  induction s with
  | zero=>simp [pow2,Circuit.evalMap,Wire.evalMap]
  | succ s ih=>
    change _*_=_
    rw [show (2:ℕ)^(s+1)=2^s+2^s by rw [pow_succ];omega, pow_add,←ih];rfl
theorem value {R:Type} [CommRing R] (s:ℕ) (x:Unit→R):
    (capped s).evalMap (Int.castRingHom R) x ()=x ()*(1+(2:R)^(2^s)):=by
  change x ()*((Int.castRingHom R) 1+(pow2 s).evalMap (Int.castRingHom R) x ())=_
  rw [map_one,pow_value]
theorem agree (s k:ℕ):
    (∀x:Unit→ZMod (2^k),(capped s).evalMap (Int.castRingHom _) x ()=x ()) ↔ k≤2^s:=by
  have iff_:((2:ZMod (2^k))^(2^s)=0) ↔ k≤2^s:=by
    have c:((2^(2^s):ℕ):ZMod (2^k))=(2:ZMod (2^k))^(2^s):=by push_cast;rfl
    rw [←c,ZMod.natCast_eq_zero_iff,Nat.pow_dvd_pow_iff_le_right (by decide:1<2)]
  constructor
  · intro h;apply iff_.mp
    have h1:=h (fun _=>1);rw [value,one_mul] at h1;exact add_eq_left.mp h1
  · intro h x;rw [value,iff_.mpr h,add_zero,mul_one]

theorem distinct (s:ℕ):(capped s).evalMap (Int.castRingHom ℤ) (fun _=>1) ()≠1:=by
  rw [value,one_mul];have h:0<(2:ℤ)^(2^s):=by positivity
  omega
theorem materialized (s:ℕ):Nat.size (2^(2^s))=2^s+1:=Nat.size_pow

theorem lift (j:ℕ) (x c:ℤ) (odd:Odd x) (h:x^2+7=(2:ℤ)^(j+3)*c):
    ∃y d:ℤ,Odd y ∧ y^2+7=(2:ℤ)^(j+4)*d ∧ (y=x ∨ y=x+2^(j+2)):=by
  let A:ℤ:=2^j
  have eq:x^2+7=8*A*c:=by rw [h];dsimp [A];ring
  have h2:(2:ℤ)^(j+2)=4*A:=by simp [A,pow_add];ring
  have h4:(2:ℤ)^(j+4)=16*A:=by simp [A,pow_add];ring
  rw [h2,h4]
  by_cases hc:Even c
  · obtain ⟨d,hd⟩:=hc;exact ⟨x,d,odd,by rw [eq,hd];ring,Or.inl rfl⟩
  · obtain ⟨b,hb⟩:=Int.not_even_iff_odd.mp hc
    obtain ⟨a,ha⟩:=odd
    refine ⟨x+4*A,b+a+1+A,⟨a+2*A,by rw [ha];ring⟩,?_,Or.inr rfl⟩
    calc (x+4*A)^2+7=(x^2+7)+8*A*x+16*A^2:=by ring
         _=16*A*(b+a+1+A):=by rw [eq,ha,hb];ring

theorem repeated (j:ℕ):∃x c:ℤ,Odd x ∧ x^2+7=(2:ℤ)^(j+3)*c:=by
  induction j with
  | zero=>exact ⟨1,1,⟨0,by norm_num⟩,by norm_num⟩
  | succ j ih=>obtain ⟨x,c,odd,h⟩:=ih;obtain ⟨y,d,o,h',_⟩:=lift j x c odd h;exact ⟨y,d,o,h'⟩

theorem finite_root (k:ℕ):∃x:ZMod (2^k),x^2+7=0:=by
  obtain ⟨x,c,_,h⟩:=repeated k
  refine ⟨(x:ZMod (2^k)),?_⟩
  have dv:(2:ℤ)^k∣x^2+7:=dvd_trans (pow_dvd_pow 2 (by omega:k≤k+3)) ⟨c,h⟩
  have z:((x^2+7:ℤ):ZMod (2^k))=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by simpa using dv)
  exact_mod_cast z
theorem no_real_root (x:ℝ):x^2+7≠0:=by nlinarith [sq_nonneg x]
end Paper7.GlobalBridge.Sharp
#print axioms Paper7.GlobalBridge.Sharp.agree
#print axioms Paper7.GlobalBridge.Sharp.finite_root
#print axioms Paper7.GlobalBridge.Sharp.no_real_root
