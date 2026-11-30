import Paper7.GlobalTaylorTradeoff
import Mathlib.Data.ZMod.Basic

/-! The adaptive X/(3-Y) observer and the exact radius needed to observe
bit h are both interpreted on the original coordinate values. -/
noncomputable section
namespace Paper7.GlobalTaylor.Path
open SharedCircuit NumericalPrecision Dyadic
open scoped Classical

def residue (b:ℕ) (r:ℚ):ZMod (2^b):=(r.num:ZMod (2^b))*(r.den:ZMod (2^b))⁻¹

theorem residue_zero (b:ℕ) (q:ℚ) (high:At rational (b:ℤ) q):residue b q=0:=by
  by_cases eq_:q=0
  · simp [eq_,residue]
  · change ((b:ℤ):WithTop ℤ)≤rational q at high;rw [rational_value _ eq_] at high
    have v:=WithTop.coe_le_coe.mp high
    change (b:ℤ)≤(padicValNat 2 q.num.natAbs:ℤ)-(padicValNat 2 q.den:ℤ) at v
    have near:b≤padicValNat 2 q.num.natAbs:=by omega
    have div:2^b∣q.num.natAbs:=(padicValNat_dvd_iff _ _).mpr (Or.inr near)
    have di:((2^b:ℕ):ℤ)∣q.num:=Int.natAbs_dvd_natAbs.mp (by simpa using div)
    rw [residue,(ZMod.intCast_zmod_eq_zero_iff_dvd q.num _).mpr di,zero_mul]

theorem odd_three:rational 3=0:=by
  have value:=rational_natural 3 (by decide);rw [padicValNat.eq_zero_of_not_dvd (by decide:¬2∣3)] at value;exact value

theorem probe (b h:ℕ) (hh:0<h) (radius:b≤h) (x y:ℚ)
    (activeX:At rational h x) (activeY:At rational h y):
    3-y≠0 ∧ residue b (x/(3-y))=0:=by
  have low:rational (3-y)=0:=by
    apply (rational.map_sub_eq_of_lt_left ?_).trans odd_three;rw [odd_three]
    exact (WithTop.coe_lt_coe.mpr (by exact_mod_cast hh : (0:ℤ)<h)).trans_le activeY
  constructor
  · intro ne_;rw [ne_,rational.map_zero] at low;exact WithTop.top_ne_coe low
  · apply residue_zero;have div:=at_div rational activeX low
    exact at_mono rational (by omega) div

def observedPath (b:ℕ) (other:ZMod (2^b)→Code Bool (ZMod (2^b)) 3):Code Bool (ZMod (2^b)) 0:=
    .gate (.sub (.constant 3) (.input true)) (.gate (.inv (.ref 0)) (.gate (.mul (.input false) (.ref 0))
      (.see b (fun _ v=>residue b (v 0)) (fun z=>if z=0 then .gate (.mul (.input false) (.input true)) (.stop 0) else other z))))

def selectedProgram:Program (Gate Bool) 4:=
    (((Program.empty.push (.sub (.constant 3) (.input true))).push (.inv (.ref 0))).push (.mul (.input false) (.ref 0))).push (.mul (.input false) (.input true))

theorem observed_execution (b h:ℕ) (hh:0<h) (radius:b≤h) (x:Bool→ℚ) (near:∀i,At rational h (x i))
    (other:ZMod (2^b)→Code Bool (ZMod (2^b)) 3):
    exec x (observedPath b other) .empty=some ⟨4,selectedProgram,0,[0]⟩ ∧ run x selectedProgram 0=x false*x true:=by
  obtain ⟨good,zero⟩:=probe b h hh radius _ _ (near false) (near true)
  rw [div_eq_mul_inv] at zero
  simp only [observedPath,exec,admissible,if_true,run,value,RationalCharged.Wire.value,Fin.cases_zero,if_pos good,zero,Option.map_some]
  exact ⟨rfl,rfl⟩

theorem high_bit (h b:ℕ) (observable:∀x:ℕ,Error rational b (x:ℚ) 0→x.testBit h=(0:ℕ).testBit h):
    h+1≤b:=by
  by_contra! no
  have e:Error rational b ((2^h:ℕ):ℚ) 0:=by
    change At rational b (((2^h:ℕ):ℚ)-0);rw [sub_zero,Nat.cast_pow,Nat.cast_ofNat]
    exact at_mono rational (by omega) (pow_value rational normalized h).ge
  have impossible:=observable (2^h) e;rw [Nat.testBit_two_pow_self,Nat.zero_testBit] at impossible;contradiction

end Paper7.GlobalTaylor.Path
#print axioms Paper7.GlobalTaylor.Path.observed_execution
#print axioms Paper7.GlobalTaylor.Path.high_bit
