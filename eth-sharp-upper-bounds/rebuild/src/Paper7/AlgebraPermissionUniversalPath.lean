import Paper7.AlgebraPermissionUniversalDecode

/-! The actual powers of the negative-one edge matrix and their exact
inverse scalar modulo the path recurrence. The inverse of −U_(d−1) is
itself in this modulus. -/
namespace Paper7.PermissionUniversalPath
open Finset PermissionUniversalSoft
open scoped Classical BigOperators
variable {U:Type} [Fintype U]

def seq:ℕ→ℤ×ℤ
  | 0=>(0,-1)
  | n+1=>let v:=seq n;(6*v.1-v.2,v.1)

def mat:Matrix Bool Bool ℤ:=edge (-1:ℤ)

theorem entries:mat false false=5 ∧ mat false true= -2 ∧ mat true false= -2 ∧ mat true true=1:=by
  obtain ⟨a,b,c,d⟩:=PermissionUniversalSoft.entries (-1:ℤ);exact ⟨by norm_num [mat,a],by norm_num [mat,c],by norm_num [mat,d],by norm_num [mat,b]⟩

theorem power (d:ℕ) (i j:Bool):(mat^d) i j=(seq d).1*mat i j-(seq d).2*(1:Matrix Bool Bool ℤ) i j:=by
  induction d generalizing i j with
  | zero=>simp [seq]
  | succ d ih=>
    obtain ⟨a,b,c,e⟩:=entries
    cases i <;> cases j <;> simp [pow_succ,Matrix.mul_apply,ih,seq,a,b,c,e] <;> ring

theorem unit_norm (n:ℕ):(seq n).1^2+(seq n).2^2-6*(seq n).1*(seq n).2=1:=by
  induction n with
  | zero=>decide
  | succ n ih=>simp only [seq];linear_combination ih

theorem coprime (n:ℕ):IsCoprime (seq n).1 (seq n).2:=
  ⟨(seq n).1-6*(seq n).2,(seq n).2,by linear_combination unit_norm n⟩

theorem grows (n:ℕ):5^n≤(seq (n+1)).1 ∧ (seq (n+1)).2≤(seq (n+1)).1:=by
  induction n with
  | zero=>decide
  | succ n ih=>change 5^(n+1)≤6*(seq (n+1)).1-(seq (n+1)).2 ∧ (seq (n+1)).1≤6*(seq (n+1)).1-(seq (n+1)).2
               rw [pow_succ];constructor <;> nlinarith only [ih.1,ih.2,show 0≤(5:ℤ)^n from by positivity]

def modulus (d:ℕ):ℕ:=(seq d).1.natAbs

theorem valid (n:ℕ):2^n<modulus (n+2):=by
  have h:=(grows (n+1)).1
  have scale:(2:ℤ)^n≤5^n:=pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have pos:0<(5:ℤ)^n:=by positivity
  have posU:0≤(seq (n+2)).1:=by rw [pow_succ] at h;nlinarith
  change 2^n<(seq (n+2)).1.natAbs
  apply Int.ofNat_lt.mp;rw [Int.natCast_natAbs,abs_of_nonneg posU,Int.natCast_pow]
  change (2:ℤ)^n<(seq (n+1+1)).1
  rw [pow_succ] at h;nlinarith only [h,scale,pos]

theorem zero (d:ℕ):((seq d).1:ZMod (modulus d))=0:=by
  have e:((modulus d:ℕ):ZMod (modulus d))=0:=ZMod.natCast_self _
  rcases h:(seq d).1 with n|n
  · rw [show Int.ofNat n=(n:ℤ) from rfl,Int.cast_natCast]
    have a:modulus d=n:=by simp [modulus,h]
    rw [←a];exact e
  · have a:modulus d=n+1:=by simp [modulus,h]
    rw [Int.cast_negSucc,←a,e,neg_zero]

theorem inverse (d:ℕ):(-(seq d).2:ZMod (modulus d))^2=1:=by
  have h:=congrArg (Int.castRingHom (ZMod (modulus d))) (unit_norm d)
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_one] at h
  change ((seq d).1:ZMod (modulus d))^2+((seq d).2:ZMod (modulus d))^2-6*(seq d).1*(seq d).2=1 at h
  simpa only [zero,zero_pow (by decide:2≠0),zero_add,mul_zero,zero_mul,sub_zero,even_two.neg_pow] using h

theorem decode (d:ℕ) (W:Weights U ℤ):
    (-(seq d).2:ZMod (modulus d))^(Fintype.card U)*(soft W (mat^d):ℤ)=(hard W:ℤ):=by
  let φ:=Int.castRingHom (ZMod (modulus d))
  let b:ZMod (modulus d):= -(seq d).2
  have Q:(fun i j=>φ ((mat^d) i j))=(fun i j=>b*(1:Matrix Bool Bool (ZMod (modulus d))) i j):=by
    ext i j;rw [power,map_sub,map_mul,map_mul];change ((seq d).1:ZMod (modulus d))*φ (mat i j)-(seq d).2*φ ((1:Matrix Bool Bool ℤ) i j)=_
    rw [zero,zero_mul,zero_sub];by_cases h:i=j <;> simp [Matrix.one_apply,h,b]
  change b^(Fintype.card U)*φ (soft W (mat^d))=φ (hard W)
  rw [mapped,Q,scale,identity,←mul_assoc,←mul_pow,show b*b=1 by simpa only [b,pow_two] using inverse d,one_pow,one_mul]
  simp [hard,map_sum]

theorem marker (d:ℕ):((mat^d)*(mat^d)) false true= -2*(seq (2*d)).1:=by
  rw [←pow_add,show d+d=2*d by omega,power,entries.2.1];simp;ring

#print axioms power
#print axioms coprime
#print axioms valid
#print axioms decode
#print axioms marker
end Paper7.PermissionUniversalPath
