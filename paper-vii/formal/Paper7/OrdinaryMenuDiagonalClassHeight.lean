import Paper7.OrdinaryMenuDiagonalOriginal

/-! The exact size of each full cell in the two-layout example.
The whole number of original batches is the divisibility witness. -/
namespace Paper7.OrdinaryMenuDiagonal.Schedule
open SourceSeats OrdinaryMenu NativePackets PermissionUniversalSchedule
def classHeight (s h:ℕ):=height (dim s h) (2*b₀ s h)
theorem class_height (s h:ℕ) (active:2≤dim s h):
    classHeight s h=(4*(2^(dim s h))^3)*q s h:=by
  let a:=dim s h
  have pos:0<a:=by change 0<dim s h;omega
  have balanced:2*2^(2*a-1)=2^(2*a):=by
    calc
      _ = (2:ℕ)^((2*a-1)+1):=(pow_succ' 2 _).symm
      _ = 2^(2*a):=by rw [show 2*a-1+1=2*a by omega]
  change (2*(q s h*2^(2*a-1)))*4*2^a=4*(2^a)^3*q s h
  calc
    _ = (2*2^(2*a-1))*q s h*4*2^a:=by ring
    _ = 4*(2^a)^3*q s h:=by rw [balanced,show 2*a=a*2 by omega,pow_mul];ring
theorem divisibility (s h:ℕ) (active:2≤dim s h):
    4*(2^(dim s h))^3∣classHeight s h:=⟨q s h,class_height s h active⟩
theorem total_from_cells (s h:ℕ) (active:2≤dim s h):
    ((64^(dim s h))^2)*classHeight s h=mass (lam s h):=by
  calc
    _=NativePackets.wires (full (dim s h) (pages (dim s h) 64 (2*b₀ s h))):=by
      simp [classHeight,height,NativePackets.wires,full,pages,pow_two,Nat.mul_assoc]
    _=mass (lam s h):=physical_mass s h active
theorem quotient (s h:ℕ) (active:2≤dim s h):
    mass (lam s h)/((64^(dim s h))^2)=classHeight s h:=by
  rw [←total_from_cells s h active,Nat.mul_div_cancel_left _ (by positivity)]
end Paper7.OrdinaryMenuDiagonal.Schedule
#print axioms Paper7.OrdinaryMenuDiagonal.Schedule.divisibility
#print axioms Paper7.OrdinaryMenuDiagonal.Schedule.quotient
