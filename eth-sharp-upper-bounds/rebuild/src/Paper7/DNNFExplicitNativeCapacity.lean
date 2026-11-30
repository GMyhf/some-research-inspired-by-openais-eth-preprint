import Paper7.AlgebraPermissionExposedAllocationBudget
import Paper7.DNNFExplicitNativeOverlap

/-! The measured linear source scale fits even the nine occurrence
ports of an un-cloned pinned variable. The full array has exactly two
equal copy halves and the prescribed whole marked batches. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PermissionExposedAllocationBudget PermissionUniversalLinearSize PermissionUniversalSchedule
open SourceSeats ExposureSeats

theorem room_nine (s m:ℕ):18*(s/bins s m+1)<(cap s m-1)*bins s m:=by
  let q:=bins s m;let r:=cap s m
  obtain ⟨positive,rp⟩:=PermissionExposedAllocationBudget.positive s m
  change 0<q at positive;change 12≤r at rp
  have available:96*(s+m+2)≤r*q^2:=dense s m
  change 18*(s/q+1)<(r-1)*q
  have qCases:q=1 ∨ 3≤q:=by
    change 64^shortLen s m=1 ∨ 3≤64^shortLen s m
    cases shortLen s m with
    | zero=>left;rfl
    | succ j=>
      right;rw [pow_succ]
      have pos:0<(64:ℕ)^j:=by positivity
      omega
  rcases qCases with h|h
  · rw [h] at available ⊢;simp only [one_pow,Nat.mul_one,Nat.div_one] at available ⊢;omega
  · have used:=Nat.div_mul_le_self s q
    have qprod:=Nat.mul_le_mul_right q h
    have rprod:=Nat.mul_le_mul_right (q*q) rp
    have rlink: (r-1)*q*q+q*q=r*q*q:=by
      have a:r-1+1=r:=by omega
      calc _=(r-1+1)*q*q:=by ring
           _=_:=by rw [a]
    have strong:18*(s/q+1)*q<((r-1)*q)*q:=by
      nlinarith only [available,used,qprod,rprod,rlink,positive]
    exact Nat.lt_of_mul_lt_mul_right strong

theorem split_copies (s m:ℕ):
    2*OrdinaryMenu.baselineQuarter (shortLen s m+2) (OrdinaryMenu.batches (exp s m) (width s m))=
      copies (exp s m) (width s m):=by
  let a:=width s m;let lm:=exp s m
  obtain ⟨lo,_,far⟩:=powers s m
  change 2≤a at lo;change 48*a≤lm-2 at far
  have exact_:(lm-(15*a+4))+(2*a-1)+1=lm-(13*a+4):=by omega
  change 2*(3*2^(lm-(15*a+4))*2^(2*(a-2+2)-1))=3*2^(lm-(13*a+4))
  rw [Nat.sub_add_cancel lo,←exact_,pow_succ,pow_add];ring

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.room_nine
#print axioms Paper7.DNNF.Explicit.NativeLayout.split_copies
