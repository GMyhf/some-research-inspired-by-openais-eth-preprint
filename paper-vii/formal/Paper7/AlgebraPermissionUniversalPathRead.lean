import Paper7.AlgebraPermissionUniversalPathHeight
import Paper7.AlgebraPermissionUniversalMark

/-! Complete integer readout after an actual word has acquired the
public 3, 5, and 19 factors. This accepts every sufficiently long
path, including the least odd such length. -/
namespace Paper7.PermissionUniversalPathRead
open Finset PermissionUniversalPath PermissionUniversalPathHeight PermissionUniversalSoft FinitePrecision
open scoped Classical
variable {E:Type} [Fintype E]

def padding (b e j:ℕ):ℕ:=3^b*5^e*19^j

theorem odd (b e j:ℕ):Odd (padding b e j):=
  ((Odd.pow (by decide:Odd 3)).mul (Odd.pow (by decide:Odd 5))).mul (Odd.pow (by decide:Odd 19))

noncomputable def unit (p b e j:ℕ):(Word p)ˣ:=ZMod.unitOfCoprime (padding b e j)
  ((Nat.coprime_two_right.mpr (odd b e j)).pow_right p)

theorem length (n d:ℕ) (room:n+2≤d):2^n<modulus d:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le room
  have h:=valid (n+m);rw [show n+m+2=n+2+m by omega] at h
  exact (Nat.pow_le_pow_right (by decide) (by omega:n≤n+m)).trans_lt h

noncomputable def read (p d k b e j h:ℕ) (w:Word p):ℕ:=
  let z:ℤ:=(((unit p b e j)⁻¹:((Word p)ˣ)):Word p)*w |>.valMinAbs
  ((-(seq d).2:ZMod (modulus d))^h*((z/(2:ℤ)^k:ℤ):ZMod (modulus d))).val

theorem clear (p k b e j:ℕ) (Y:ℤ) (fit:2*((2:ℤ)^k*Y).natAbs<2^p):
    (((((unit p b e j)⁻¹:((Word p)ˣ)):Word p)*
       ((((padding b e j:ℕ):ℤ)*((2:ℤ)^k*Y):ℤ):Word p)).valMinAbs)/(2:ℤ)^k=Y:=by
  have hu:((unit p b e j:((Word p)ˣ)):Word p)=((padding b e j:ℕ):Word p):=rfl
  rw [Int.cast_mul,Int.cast_natCast,←hu,←mul_assoc,Units.inv_mul,one_mul,PermissionUniversalDecode.center _ fit,
    Int.mul_ediv_cancel_left _ (by positivity:(2:ℤ)^k≠0)]

theorem original (W:Weights E ℤ) (n d k b e j M p count:ℕ) (row:∀z,|W z|≤1)
    (hardCount:hard W=(count:ℤ)) (bound:count≤2^n) (long:n+2≤d+1)
    (cols:2*k≤M) (used:2*((d+1)*Fintype.card E)≤M) (large:0<M) (width:8*M<p):
    read p (d+1) k b e j (Fintype.card E)
      ((((padding b e j:ℕ):ℤ)*((2:ℤ)^k*soft W (mat^(d+1))):ℤ):Word p)=count:=by
  have fit:=fits d k M p W row cols used large width
  dsimp only [read]
  rw [clear p k b e j _ fit,decode,hardCount,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (bound.trans_lt (length n _ long))]

#print axioms clear
#print axioms original
end Paper7.PermissionUniversalPathRead
