import Paper7.NormalBarrierSparseWalshCIRegister

/-! Executable signed arithmetic for the sparse transform and decoder.
Both magnitudes enter the Boolean register program, whose result cells
determine the returned magnitude and every data-dependent comparison. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Register

def width (x y : ℕ) := 2*((max x y).log2+2)

theorem width_cap (x y W : ℕ) (a : x<2^W) (b : y<2^W) : width x y≤2*W+4 := by
  by_cases z:max x y=0
  · simp [width,z]
  · have l:= (Nat.log2_lt z).2 (max_lt a b)
    unfold width;omega

theorem fits (x y : ℕ) :
    let W:=width x y
    x+y<2^W ∧ x*y<2^W ∧ x<2^W ∧ y<2^W := by
  let h:=(max x y).log2+1
  have a:x<2^h:= (le_max_left x y).trans_lt Nat.lt_log2_self
  have b:y<2^h:= (le_max_right x y).trans_lt Nat.lt_log2_self
  have p:0<2^h:=Nat.two_pow_pos _
  have product:=Nat.mul_lt_mul_of_le_of_lt a.le b (by omega : 0<2^h)
  have square:2^(width x y)=2^h*2^h*4:=by
    rw [show width x y=h+h+2 by dsimp [width,h];omega,pow_add,pow_add];rfl
  dsimp only
  rw [square];refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [product,a,b,p,Nat.mul_le_mul_left (2^h) (by omega : 1≤2^h)]

def sign (s : Bool) (m : ℕ) : ℤ := if s then -(m:ℤ) else m

def combined (s : Bool) (x : ℕ) (t : Bool) (y : ℕ) :=
  let W:=width x y
  if s=t then sign s (add W x y) else
    if less W x y then sign t (sub W y x) else sign s (sub W x y)

theorem combined_value (s : Bool) (x : ℕ) (t : Bool) (y : ℕ) :
    combined s x t y=sign s x+sign t y := by
  obtain ⟨sum_,_,a,b⟩:=fits x y
  by_cases z:x<y
  · cases s <;> cases t <;> simp [combined,sign,add_read _ _ _ sum_,less_read _ _ _ a b,z,sub_read _ _ _ z.le b,Nat.cast_sub z.le] <;> omega
  · have e:y≤x:=by omega
    cases s <;> cases t <;> simp [combined,sign,add_read _ _ _ sum_,less_read _ _ _ a b,z,sub_read _ _ _ e a,Nat.cast_sub e] <;> omega

def negative : ℤ→Bool | .ofNat _=>false | .negSucc _=>true

theorem reconstruct (x : ℤ) : sign (negative x) x.natAbs=x := by cases x <;> rfl

def plus (x y : ℤ) := combined (negative x) x.natAbs (negative y) y.natAbs
def difference_ (x y : ℤ) := plus x (-y)
def product (x y : ℤ) := sign (xor (negative x) (negative y)) (mul (width x.natAbs y.natAbs) x.natAbs y.natAbs)
def abs_ (x : ℤ) : ℤ := (x.natAbs:ℕ)
def leNat (x y : ℕ) := !(less (width x y) y x)
def magLe (x y : ℤ) := leNat x.natAbs y.natAbs
def atMost (x y : ℤ) :=
  if negative x=negative y then
    if negative x then leNat y.natAbs x.natAbs else leNat x.natAbs y.natAbs
  else negative x

theorem plus_value (x y : ℤ) : plus x y=x+y := by simp only [plus,combined_value,reconstruct]
theorem diff_value (x y : ℤ) : difference_ x y=x-y := by rw [difference_,plus_value,sub_eq_add_neg]
theorem prod_value (x y : ℤ) : product x y=x*y := by
  rw [product,mul_read _ _ _ (fits ..).2.1]
  have pair (p q:Bool) (a b:ℕ) : sign (xor p q) (a*b)=sign p a*sign q b := by
    cases p <;> cases q <;> simp [sign]
  rw [pair,reconstruct,reconstruct]
theorem abs_value (x : ℤ) : abs_ x=|x| := Int.natCast_natAbs _
theorem nat_le (x y : ℕ) : leNat x y=decide (x≤y) := by
  have eq:width x y=width y x:=by simp only [width,max_comm x y]
  simp only [leNat,eq,less_read _ _ _ (fits y x).2.2.1 (fits y x).2.2.2]
  by_cases h:x≤y <;> simp [h]
  omega
theorem mag_le (x y : ℤ) : magLe x y=decide (x.natAbs≤y.natAbs) := nat_le .. 
theorem at_most (x y : ℤ) : atMost x y=decide (x≤y) := by
  cases x <;> cases y <;> simp [atMost,negative,nat_le] <;> omega

def quotient (x : ℤ) (y : ℕ) : ℤ := match x with
  | .ofNat n=>((divrem (width n y) n y).1:ℕ)
  | .negSucc n=>Int.negSucc (divrem (width n y) n y).1

theorem quotient_value (x : ℤ) (y : ℕ) (p : 0<y) : quotient x y=x/(y:ℤ) := by
  cases x with
  | ofNat n=>rw [quotient,divrem_read _ _ _ (fits ..).2.2.1 (fits ..).2.2.2 p];rfl
  | negSucc n=>cases y with
    | zero=>omega
    | succ k=>rw [quotient,divrem_read _ _ _ (fits ..).2.2.1 (fits ..).2.2.2 p];rfl

end Paper7.NormalBarrier.SparseWalshCI.Register
#print axioms Paper7.NormalBarrier.SparseWalshCI.Register.combined_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Register.quotient_value
