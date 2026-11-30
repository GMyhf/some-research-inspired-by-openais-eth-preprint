import Paper7.NativeGraphRankField

/-! Convert the measured class maximum and chronological edge rank to
actual source packet and slot numbers. The original slot rotation acts
on the full six-bit symbols of both independent endpoint words. -/
namespace Paper7.NativeGraphTable
open NativePhysicalSlots.Packing NativePhysicalSlots NativeGraphLabels NativeGraphTrial NativeGraphProgram SourceSeats
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField

def sideCount (P:Ports k):Field k:=sixthRoot (P.dims 3)
def topLoad (P:Ports k):Field k:=maximumField P.table (P.dims 0) P.classes_
def numCopies (P:Ports k):Field k:=
  (((topLoad P).add (sideCount P)).sub (input (.constant 1))).quot (sideCount P)
def numPackets (P:Ports k):Field k:=(input P.classes_).mul (numCopies P)
def seat (P:Ports k) (e:Term k):Field k:=(rankField P e).rem (sideCount P)
def batch (P:Ports k) (e:Term k):Field k:=(rankField P e).quot (sideCount P)
def rotated (right:Bool) (P:Ports k) (e:Term k):Field k:=
  turned (P.dims 3) (sideCount P) (seat P e) (sideField right P e) (sideField (!right) P e)
def packetId (P:Ports k) (e:Term k):Field k:=
  (batch P e).add ((numCopies P).mul ((rotated true P e).add ((input (P.dims 3)).mul (rotated false P e))))

theorem counts_ (P:Ports k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y):
    let tag:=graphTag x y a
    Exact (sideCount P) v m C (2^a) ∧ Exact (numCopies P) v m C (copies tag) ∧ Exact (numPackets P) v m C (packets tag):=by
  let tag:=graphTag x y a
  have pow_:(P.dims 3).eval v=(2^a)^6:=ready.sizes_.2.2.2.trans (by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl)
  have side:=root_ (P.dims 3) v m C (2^a) pow_
  have peak_:=maximum_read P.table (P.dims 0) P.classes_ v m C tag ready.ranks_ ready.room ready.sizes_.1 ready.count
  have one:Exact (input (.constant 1)) v m C 1:=entered _ _ _ _
  have copy_:Exact (numCopies P) v m C (copies tag):=((peak_.plus side).minus one).div side (Nat.two_pow_pos _)
  have dc:Exact (input P.classes_) v m C (classes a):=ready.count ▸ entered _ _ _ _
  exact ⟨side,copy_,dc.times copy_⟩

theorem addresses (P:Ports k) (e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (i:Fin E) (idx:e.eval v=i.val):
    let tag:=graphTag x y a
    Exact (packetId P e) v m C (placement tag i).1.val ∧ Exact (seat P e) v m C (placement tag i).2.val:=by
  let tag:=graphTag x y a;let s:=Packing.slot tag i;let c:=tag i
  obtain ⟨sd,copies_,_⟩:=counts_ P v m C x y ready
  have ord:=rank_read P e v m C x y ready i idx
  have real:Exact (seat P e) v m C s.val:=ord.mod sd (Nat.two_pow_pos _)
  have cp:Exact (batch P e) v m C (Packing.copy tag i).val:=ord.div sd (Nat.two_pow_pos _)
  have left_:Exact (sideField false P e) v m C (finFunctionFinEquiv c.1).val:=side_read false P e v m C x y ready i idx
  have right_:Exact (sideField true P e) v m C (finFunctionFinEquiv c.2).val:=side_read true P e v m C x y ready i idx
  have lo:Exact (rotated false P e) v m C (finFunctionFinEquiv (turn s c).1).val:=turned_ _ c s ready.sizes_.2.2.2 sd real left_ right_
  have hi:Exact (rotated true P e) v m C (finFunctionFinEquiv (turn s c).2).val:=turned_ _ c.swap s ready.sizes_.2.2.2 sd real right_ left_
  have W_:Exact (input (P.dims 3)) v m C (W a):=ready.sizes_.2.2.2 ▸ entered _ _ _ _
  exact ⟨cp.plus (copies_.times (hi.plus (W_.times lo))),real⟩

end Paper7.NativeGraphTable
#print axioms Paper7.NativeGraphTable.addresses
