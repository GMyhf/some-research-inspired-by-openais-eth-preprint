import Paper7.QuantumFixedGates
import Mathlib.Data.Nat.Size

/-! Numerical compression of an arbitrary chronological single-wire
segment. Its exact numerator is evaluated in the four integer coordinates
and each coefficient uses at most one bit per gate plus a constant. -/
namespace Paper7.QuantumSegments
open QuantumCyclotomic QuantumGates
abbrev Matrix2 (R:Type):=Bool→Bool→R
def comp (A B:Matrix2 Word):Matrix2 Word:=fun y x=>add (mul (A y false) (B false x)) (mul (A y true) (B true x))
def complexComp (A B:Matrix2 ℂ):Matrix2 ℂ:=fun y x=>A y false*B false x+A y true*B true x
def ident:Matrix2 Word:=identity
def matrix:(L:List Single)→Matrix2 Word
  | []=>ident
  | g::gs=>comp (matrix gs) (single g)
noncomputable def standard:(L:List Single)→Matrix2 ℂ
  | []=>fun y x=>if y=x then 1 else 0
  | g::gs=>complexComp (standard gs) (oneGate g)
def count:(L:List Single)→ℕ
  | []=>0 | g::gs=>k1 g+count gs
theorem value_comp (A B:Matrix2 Word) (y x:Bool):value (comp A B y x)=complexComp (fun b a=>value (A b a)) (fun b a=>value (B b a)) y x:=by
  simp [comp,complexComp]
theorem standard_value (gs:List Single) (y x:Bool):value (matrix gs y x)/scale^(count gs)=standard gs y x:=by
  induction gs generalizing x y with
  | nil=>cases y <;>cases x <;>simp [matrix,standard,ident,identity,count]
  | cons g gs ih=>
    rw [matrix,value_comp,standard,count,pow_add]
    unfold complexComp;rw [←ih y false,←ih y true,←single_value g false x,←single_value g true x]
    field_simp [scale_ne]
theorem height_ (gs:List Single) (y x:Bool):height (matrix gs y x)≤2^gs.length:=by
  induction gs generalizing x y with
  | nil=>cases x <;>cases y <;>decide
  | cons g gs ih=>
    let A:=matrix gs;let B:=single g
    have each (b:Bool):height (mul (A y b) (B b x))≤2^gs.length:=
      (height_mul ..).trans ((Nat.mul_le_mul (ih y b) (single_height g b x)).trans_eq (Nat.mul_one _))
    exact (height_add ..).trans ((Nat.add_le_add (each false) (each true)).trans_eq (by rw [List.length_cons,pow_succ];omega))
theorem bits (gs:List Single) (y x:Bool):Nat.size (height (matrix gs y x))≤gs.length+1:=by
  rw [Nat.size_le];exact (height_ gs y x).trans_lt (by rw [pow_succ];have pos:=Nat.two_pow_pos gs.length;omega)
#print axioms standard_value
#print axioms bits
end Paper7.QuantumSegments
