import Paper7.PrecisionTransportPublicCoefficients
import Paper7.NativeHermiteMeshWeight

/-! Both signed integers for a quotient-jet coefficient fit the
physical two-word Hermite source frame. This also bounds every partial
nodal product and power before the ratio is reduced. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeHermiteMachine NativeHermiteMachine.Mesh NativeMesh FinitePrecision NativeDfsSchedule.Point.Menu
  HermiteEmitter
open scoped Classical BigOperators
theorem abs_grid (a k:ℕ) (range:k<2^(a+1)):(coord a k).natAbs≤2^a:=by
  have z:=grid_height a k range
  rw [←Int.natCast_natAbs] at z;exact_mod_cast z
theorem prefix_product (Q a H i:ℕ) (n:ℕ→ℕ) (x:ℕ→ℤ) (y:ℤ) (small:∀j<Q,n j≤H)
    (bits:∀j<Q,(x j).natAbs≤2^a) (fit:y.natAbs≤2^a) (S:Finset ℕ) (inside:S⊆Finset.range Q):
    (∏j∈S,if j=i then (1:ℤ) else (y-x j)^n j).natAbs≤2^((a+1)*H*Q):=by
  rw [show (∏j∈S,if j=i then (1:ℤ) else (y-x j)^n j).natAbs=∏j∈S,(if j=i then (1:ℤ) else (y-x j)^n j).natAbs from map_prod Int.natAbsHom _ _]
  have per (j:ℕ) (hj:j∈S):(if j=i then (1:ℤ) else (y-x j)^n j).natAbs≤2^((a+1)*H):=by
    have hit:=Finset.mem_range.mp (inside hj)
    by_cases eq_:j=i
    · rw [if_pos eq_];exact Nat.one_le_two_pow
    · rw [if_neg eq_,Int.natAbs_pow,pow_mul]
      have d:(y-x j).natAbs≤2^(a+1):=by
        apply (Int.natAbs_sub_le ..).trans;rw [pow_succ];have hi:=bits j hit;omega
      exact (Nat.pow_le_pow_left d _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (small j hit))
  have s_:S.card≤Q:=(Finset.card_le_card inside).trans_eq (Finset.card_range _)
  apply (Finset.prod_le_prod' per).trans
  rw [Finset.prod_const,←pow_mul];exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s_)
theorem frame_room (a H Q j:ℕ) (fit:j≤H):
    (a+1)*H*Q+(a+1)*j+2≤outputWidth Q H a:=by
  have s:H≤(H+1)^3:=(Nat.le_succ H).trans (Nat.le_self_pow (by decide:3≠0) _)
  have q:Q*H≤(Q+1)*(H+1)^3:=by nlinarith [Nat.mul_le_mul_left Q s]
  have e:H*Q+j≤2*rowSize Q H+H+1:=by unfold rowSize;nlinarith only [q,fit,Nat.zero_le ((Q+1)*(H+1)^3)]
  have h:=(Nat.mul_le_mul (show a+1≤a+H+2 by omega) e)
  unfold outputWidth heightExponent;nlinarith only [h]
theorem heights {a u M:ℕ} (t:Points a u) (j:Fin (count (h M u) t)):
    let W:=outputWidth (2^(a+1)) (h M u*u) a*count (h M u) t
    2*(left (M:=M) t j.val).natAbs<2^W ∧ 2*(right (M:=M) t j.val).natAbs<2^W:=by
  let Q:=2^(a+1);let H:=h M u*u;let k:=number t;let n:=orderAt a u (h M u)
  have fit:count (h M u) t≤H:=(chosen_order (h M u) t) ▸ bounded_order a u (h M u) k.val
  have top (y:ℤ) (hy:y.natAbs≤2^a):
      (NativeHermiteMachine.product Q k.val (coord a) n y).natAbs≤2^((a+1)*H*Q):=
    prefix_product Q a H k.val n (coord a) y (fun j _=>bounded_order a u (h M u) j) (abs_grid a) hy _ (Finset.Subset.refl _)
  have pos:0<count (h M u) t:=Nat.zero_lt_of_lt j.isLt
  have ww:= (frame_room a H Q j.val (j.isLt.le.trans fit)).trans (Nat.le_mul_of_pos_right _ pos)
  let E:=(a+1)*H*Q+(a+1)*j.val
  have digits (v:ℕ) (bound:v≤2^E):2*v<2^(outputWidth Q H a*count (h M u) t):=by
    have p:0<2^E:=Nat.two_pow_pos E
    apply (Nat.mul_le_mul_left 2 bound).trans_lt;apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) ww)
    change 2*2^E<2^(E+2);rw [pow_succ,pow_succ];omega
  obtain ⟨l,r⟩:=scanned (M:=M) t j.val
  rw [l,r,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_pow]
  have z:=top 0 (Nat.zero_le _);have h:=abs_grid a k.val k.isLt;have d:=top _ h
  have outer:(coord a k.val).natAbs^j.val≤2^((a+1)*j.val):=by
    rw [pow_mul];exact Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _
  exact ⟨digits _ ((Nat.mul_le_mul z outer).trans_eq (pow_add ..).symm),digits _ ((Nat.mul_le_mul_right _ d).trans_eq (pow_add ..).symm)⟩
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.heights
