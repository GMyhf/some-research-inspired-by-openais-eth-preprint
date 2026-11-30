import Paper7.DNNFExplicitNativeReadSeats

/-! Read the actual row, column and within-cell ordinal of both sides
from the returned physical file; these three determine the full
reserved segment, including every copy and narrow slot. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PermissionExposedFirstFit SourceSeats ExposureSeats
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable (N:ℕ) [NeZero N]
instance bucket_count (N:ℕ):NeZero (buckets N):=inferInstanceAs (NeZero (64^short N))
omit [NeZero N] in
theorem positive:0<capacity N:=by rw [capacity_eq];have:12≤PermissionExposedAllocationBudget.cap (sites N) (2*wires N):=(PermissionExposedAllocationBudget.positive ..).2;omega
theorem load_ok (i:ℕ) (hi:i≤wires N) (r c:Fin (buckets N)):
    state (capacity N) (endpointPair N) i r c≤capacity N:=
  PermissionExposedFirstFit.capacity (capacity N) (9*(sites N/buckets N+1)) (endpointPair N) i (slack N)
    (fun u=>((monotone_mass _ u) hi).trans (sparse (indexed N) 9 (degree N) u)) r c
def decoded (a:ℕ) (m:ℤ→Bool) (u:Wire N×Bool):Option (Segment (short N) 64 (pages N)):=
  let i:=(wireId N u.1).val;let q:=buckets N;let R:=capacity N
  let n:=rank m a (wires N) q R i u.2
  if h:n<R then some (seatOf (short N) (pages N) (sourceSide m a q i u.2) (column m a (wires N) q R i) ⟨n,h⟩)
  else none

theorem full_slot (a:ℕ) (m:ℤ→Bool) (run:returned (capacity N) (wires N) a (endpointPair N) m) (u:Wire N×Bool):
    decoded N a m u=some (place N u):=by
  let i:=wireId N u.1;let es:=endpointPair N;let R:=capacity N
  have good:=rank_read run (positive N) i u.2 (load_ok N i.val i.isLt.le)
  have bound:ordinal R es i.val u.2<R:=ordinal_lt R _ _ es _ (slack N) (fun r=>
    ((monotone_mass _ r) i.isLt).trans (sparse (indexed N) 9 (degree N) r))
  have loc:=side_read run i u.2
  have col:=col_read run (positive N) i
  let q:=buckets N
  change rank m a (wires N) q R i.val u.2=ordinal R es i.val u.2 at good
  change sourceSide m a q i.val u.2=PermissionExposedFirstFit.owner (es i.val) u.2 at loc
  change column m a (wires N) q R i.val=color R es i.val at col
  change (if h:rank m a (wires N) q R i.val u.2<R then some (seatOf (short N) (pages N)
    (sourceSide m a q i.val u.2) (column m a (wires N) q R i.val) ⟨rank m a (wires N) q R i.val u.2,h⟩) else none)=_
  rw [dif_pos (good.trans_lt bound),loc,col]
  apply congrArg some
  change seatOf _ _ _ _ _=seatOf _ _ _ _ _
  exact congrArg (seatOf (short N) (pages N) _ _) (Fin.ext good)

omit N [NeZero N] in
theorem signed_file_slots:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool) (u:Wire N×Bool),
      decoded N (start N z) (outputRAM N z f) u=some (place N u):=by
  obtain ⟨D,o,f,A,e,print_,calc_⟩:=original_ports
  exact ⟨D,o,f,A,e,print_,fun N _ z u=>full_slot N _ _ (calc_ N z) u⟩

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.signed_file_slots
