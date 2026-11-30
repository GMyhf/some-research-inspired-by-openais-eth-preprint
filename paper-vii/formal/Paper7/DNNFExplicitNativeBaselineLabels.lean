import Paper7.DNNFExplicitNativeBaselineSlots

/-! The numerical half-seat bijection has the required row and column
word on each old wire. Each new auxiliary equality has the same full
column word on its two numerically paired ends. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentBits PermissionBareWholeSlots
open PermissionBareVacancyRank PermissionExposedCompactRank
variable (N:ℕ) [NeZero N]

omit [NeZero N] in
theorem halfColumn (s:halfSeat N):
    (halfID N s).val/PermissionBareWholeSlots.span (buckets N) (capacity N+capacity N)
      =(finFunctionFinEquiv (cell s).2).val:=by
  rw [id_value];apply column_of
  · exact (finFunctionFinEquiv (cell s).1).isLt.trans_eq (full_count _)
  · exact ((within (short N+2) (half N)).symm (s.1.2,s.2)).isLt.trans_eq (halfHeight N)

theorem old_classes (e:Wire N) (b:Bool):
    cell (seats N (.inl (e,b)))=(rowWords N (owner N (e,b)),colWords N e):=by
  let s:=seats N (.inl (e,b));let i:=wireId N e;let R:=capacity N;let q:=buckets N;let es:=endpointPair N
  have addr:=old_id N e b;rw [id_value] at addr
  have row:(finFunctionFinEquiv (cell s).1).val<4096*q:=(finFunctionFinEquiv (cell s).1).isLt.trans_eq (full_count _)
  have slot:((within (short N+2) (half N)).symm (s.1.2,s.2)).val<R+R:=
    ((within ..).symm (s.1.2,s.2)).isLt.trans_eq (halfHeight N)
  obtain ⟨hr,hc,_⟩:=num_unique (q:=q) row
    (Nat.mul_lt_mul_of_pos_left (PermissionExposedFirstFit.owner (es i.val) b).isLt (by decide)) slot
    ((fitsOld N i b).trans_le (Nat.le_add_right R R)) addr
  have own:PermissionExposedFirstFit.owner (es i.val) b=bucket (q:=q) (siteId N (owner N (e,b))):=by
    have eq:=actual_owner (q:=q) (indexed N) i b
    simpa only [i,indexed,Equiv.symm_apply_apply] using eq
  refine Prod.ext (finFunctionFinEquiv.injective (Fin.ext ?_)) (finFunctionFinEquiv.injective (Fin.ext ?_))
  · exact hr.trans ((congrArg (fun v:Fin q=>4096*v.val) own).trans (padded_label ..).symm)
  · exact hc.trans (padded_label ..).symm

theorem pad_classes (p:Fin (pads N)):
    (cell (seats N (.inr (p,false)))).2=(cell (seats N (.inr (p,true)))).2:=by
  let q:=buckets N;let R:=capacity N;let es:=endpointPair N;let H:=R+R;let n:=arraySize q H;let f:=baseFlags N
  let lo:=seats N (.inr (p,false));let hi:=seats N (.inr (p,true))
  have low:=selected f n (2*p.val) (by
    change 2*p.val<holeNum N
    have lt:=(pairID N (p,false)).isLt;rw [pair_val] at lt;simpa using lt)
  have high:=selected f n (2*p.val+1) (by
    change 2*p.val+1<holeNum N
    have lt:=(pairID N (p,true)).isLt;rw [pair_val] at lt;exact lt)
  have width:0<PermissionBareWholeSlots.span q H:=Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos q))
    (by have:=positive N;dsimp [H,R];omega)
  have same:=pair_column f (PermissionBareWholeSlots.span q H) width
    (fun c=>even_prefix R (wires N) es (positive N) (fitsOld N) c) p.val _ _ low.2.1 low.2.2 high.2.2
  apply finFunctionFinEquiv.injective;apply Fin.ext
  rw [←halfColumn,←halfColumn,pad_id,pad_id]
  simpa only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] using same

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.pad_classes
