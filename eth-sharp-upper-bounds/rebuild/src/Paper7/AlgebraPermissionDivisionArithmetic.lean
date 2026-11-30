import Mathlib.Data.Nat.Bits
import Paper7.NativeBinaryCompare

/-! Arithmetic invariant of binary long division. Each digit uses
one comparison against the original positive divisor and at most
one genuine subtraction. -/
namespace Paper7.PermissionDivisionArithmetic

def hit (v y:ℕ):Bool:=decide (y≤v)
def residue (v y:ℕ):ℕ:=v-(if hit v y then y else 0)

theorem val (b:Bool) (x:ℕ):Nat.bit b x=2*x+b.toNat:=by cases b <;> simp [Nat.bit]

theorem phase (x y:ℕ) (b:Bool) (hy:0<y):
    let v:=Nat.bit b (x%y)
    (Nat.bit b x)/y=Nat.bit (hit v y) (x/y) ∧ (Nat.bit b x)%y=residue v y:=by
  let v:=Nat.bit b (x%y)
  let t:=hit v y
  have rem:=Nat.mod_lt x hy
  have digit:b.toNat≤1:=by cases b <;> decide
  have less:v<2*y:=by dsimp [v];rw [val];omega
  have eql:Nat.bit b x=y*Nat.bit t (x/y)+residue v y:=by
    have decomp:=Nat.mod_add_div x y
    rw [val,val];unfold residue
    by_cases test:y≤v
    · have bit:t=true:=by simp [t,hit,test]
      simp only [show hit v y=true from bit,if_true,bit,Bool.toNat_true]
      have vx:v=2*(x%y)+b.toNat:=val .. 
      have add_:v-y+y=v:=Nat.sub_add_cancel test
      nlinarith only [decomp,vx,add_]
    · have bit:t=false:=by simp [t,hit,test]
      simp only [show hit v y=false from bit,Bool.false_eq_true,if_false,bit,Bool.toNat_false,Nat.sub_zero,Nat.add_zero]
      have vx:v=2*(x%y)+b.toNat:=val .. 
      nlinarith only [decomp,vx]
  have rb:residue v y<y:=by unfold residue hit;split <;> simp_all;omega
  change (Nat.bit b x)/y=Nat.bit t (x/y) ∧ (Nat.bit b x)%y=residue v y
  rw [eql,Nat.mul_add_div hy,Nat.div_eq_of_lt rb,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt rb]
  exact ⟨rfl,rfl⟩

theorem small (x y:ℕ) (b:Bool):Nat.bit b (x%y)≤Nat.bit b x:=by
  rw [val,val];gcongr;exact Nat.mod_le .. 

theorem digit (x:ℕ):Nat.bit (decide (x%2=1)) (x/2)=x:=by
  rw [val];by_cases eq:x%2=1 <;> simp [eq] <;> omega

#print axioms phase
#print axioms small
end Paper7.PermissionDivisionArithmetic
