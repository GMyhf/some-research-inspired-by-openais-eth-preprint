import Paper7.RegionTableTapeAccess

namespace Paper7.RegionHierarchy.Tables.SequentialTable
open WordSimulation.MultiTape

theorem retreat (w:Option Bool) (xs:List Bool) (m:ℤ→Bool) (p a:ℕ) (bit:Bool):
    run (returner w) (stand xs m p a (ctrl true false bit)) (max p a+1)=stand xs m 0 0 (ctrl true true bit):=by
  generalize eq:max p a=j
  induction j using Nat.strong_induction_on generalizing p a with
  | h j ih=>
    cases j with
    | zero=>
      have p0:p=0:=by omega
      have a0:a=0:=by omega
      subst p;subst a;exact home_step w xs m 0 0 bit
    | succ j=>
      have next:max (p-1) (a-1)=j:=by omega
      have notEnd:¬(p=0 ∧ a=0):=by omega
      rw [ReductionCalls.run_front,home_step,decide_eq_false notEnd]
      exact ih j (by omega) (p-1) (a-1) next

theorem combined (w:Option Bool) (xs:List Bool) (m:ℤ→Bool) (p a:ℕ):
    let I:=stand xs m p a (ctrl false false false);let F:=stand xs (changed w m a) 0 0 (ctrl true true (m a))
    run (returner w) I (max p a+2)=F ∧ (returner w).table[code (read F)]=none:=by
  refine ⟨?_,by rw [fetched];rfl⟩
  rw [ReductionCalls.run_front,seen];exact retreat w xs _ p a (m a)

def accessor (w:Option Bool):Machine (3+3+1) 4 4:=Sequential.machine seeker (returner w) (ctrl false false false)
def boot (xs:List Bool) (m:ℤ→Bool):Config (3+3+1) 4 4:=Sequential.leftState (ctrl false false false) (image xs m 0 0)
def returned (w:Option Bool) (xs:List Bool) (m:ℤ→Bool):Config (3+3+1) 4 4:=
  let id:=BinaryLoader.value xs 0
  Sequential.rightState (image xs m xs.length id).register (stand xs (changed w m id) 0 0 (ctrl true true (m id)))

theorem access (w:Option Bool) (xs:List Bool) (m:ℤ→Bool):
    let id:=BinaryLoader.value xs 0;let C:=boot xs m
    ∃t,t≤BinaryLoader.work xs 0+max xs.length id+3 ∧
      run (accessor w) C t=returned w xs m ∧ (accessor w).table[code (read (run (accessor w) C t))]=none:=by
  let id:=BinaryLoader.value xs 0;let C:=image xs m 0 0;let B:=image xs m xs.length id
  let J:=stand xs m xs.length id (ctrl false false false)
  have joined:Sequential.transfer (ctrl false false false) B=J:=by
    have z:=as_stand xs m xs.length id;change Sequential.transfer _ (image xs m xs.length id)=_
    rw [z];rfl
  obtain ⟨one,halt,_⟩:=arrived xs m
  have stop:seeker.table[code (read (run seeker C (BinaryLoader.work xs 0)))]=none:=one ▸ halt
  obtain ⟨t,cost,done_⟩:=Sequential.execute_by seeker (returner w) (ctrl false false false) (ctrl false false false) C
    (BinaryLoader.work xs 0) (max xs.length id+2) stop
  change run (accessor w) (boot xs m) t=Sequential.rightState _ (run (returner w) (Sequential.transfer _ _) _) at done_
  rw [one,joined,(combined w xs m xs.length id).1] at done_
  refine ⟨t,by omega,done_,?_⟩
  rw [done_];apply (Sequential.right_stopped ..).mpr
  exact (combined w xs m xs.length id).2

theorem at_origin (w:Option Bool) (xs:List Bool) (m:ℤ→Bool) (i:Fin 4):(returned w xs m).head i=0:=by fin_cases i <;>rfl
theorem old_bit (w:Option Bool) (xs:List Bool) (m:ℤ→Bool):(returned w xs m).register (Sequential.rightRef (q:=3) (2:Fin 3))=m (BinaryLoader.value xs 0):=by
  simp only [returned,Sequential.rightState,Sequential.registers_right];rfl

end Paper7.RegionHierarchy.Tables.SequentialTable
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.access

