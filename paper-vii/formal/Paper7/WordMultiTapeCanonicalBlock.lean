import Paper7.WordMultiTapeRowRelocation

/-! Run an arbitrary fixed Boolean block at runtime-selected external
addresses and an independently located scratch arena. Inputs may alias;
consecutive output bits start at the end of the block's charged gates. -/
namespace Paper7.WordSimulation.MultiTape.Flat.Relative
open Interpreter

def wires (j : Fin n) : Sig:=⟨j.val,false⟩
def body (c : Block (Fin n) (Fin o)):=materialize c wires n id

theorem above (c : Block (Fin n) (Fin o)) : Above n (body c) := by
  have C:=correct c wires n (fun j=>j.isLt)
  intro r h
  rcases List.mem_append.mp h with l|q
  · exact C.above r l
  · obtain ⟨j,_,rfl⟩:=prefix_mem _ _ _ _ q
    change n≤n+c.gates+j.val
    omega

theorem inside (c : Block (Fin n) (Fin o)) : Inside (n+c.gates+o) (body c) := by
  let N:=lower c wires n
  have C:=correct c wires n (fun j=>j.isLt)
  intro r h
  rcases List.mem_append.mp h with l|q
  · exact extend_inside (Nat.le_add_right _ _) C.inside r l
  · obtain ⟨j,_,rfl⟩:=prefix_mem _ _ _ _ q
    change (N.out j).cell<_ ∧ (N.out j).cell<_ ∧ n+c.gates+j.val<_
    have b:(N.out j).cell<n+c.gates+o:=(C.outputs j).trans_le (Nat.le_add_right _ _)
    exact ⟨b,b,Nat.add_lt_add_left j.isLt _⟩

theorem length (c : Block (Fin n) (Fin o)) : (body c).length=c.gates+o := by
  simp [body,materialize,prefix_length,(correct c wires n (fun j=>j.isLt)).length]

theorem logical_output (c : Block (Fin n) (Fin o)) (m : ℤ→Bool) (j : Fin o) :
    rows 0 m (body c) (n+c.gates+j.val:ℕ)=c.run (fun i=>m i.val) j := by
  let N:=lower c wires n
  have C:=correct c wires n (fun i=>i.isLt)
  have bit:=copy_value (N.out ∘ id) (n+c.gates) (fun i=>C.outputs i) (rows 0 m N.body) o le_rfl j j.isLt
  change rows 0 m (N.body++_) _=_
  rw [rows_append]
  refine bit.trans ?_
  simpa [wires,sample] using congrFun (C.value m) j

def instantiated (c : Block (Fin n) (Fin o)) (pins : Fin n→ℕ) (base : ℕ) :=
  (body c).map (relocate (addresses pins base))

theorem output (c : Block (Fin n) (Fin o)) (pins : Fin n→ℕ) (base : ℕ) (fit : ∀i,pins i<base)
    (m : ℤ→Bool) (j : Fin o) : rows 0 m (instantiated c pins base) (base+c.gates+j.val:ℕ)=c.run (fun i=>m (pins i)) j := by
  let p:=addresses pins base
  let v:=logical p m
  have link:=placed pins base fit (body c) (above c) m (n+c.gates+j.val)
  have out : p (n+c.gates+j.val)=base+c.gates+j.val:=by simp [p,addresses,show ¬n+c.gates+j.val<n by omega];omega
  change rows 0 m (instantiated c pins base) (p _) = rows 0 v (body c) _ at link
  rw [out] at link
  refine link.trans ((logical_output c v j).trans ?_)
  have eq : (fun i : Fin n=>v i.val)=(fun i=>m (pins i)):=by funext i;simp [v,logical,p,addresses,i.isLt]
  rw [eq]

end Paper7.WordSimulation.MultiTape.Flat.Relative
#print axioms Paper7.WordSimulation.MultiTape.Flat.Relative.output
