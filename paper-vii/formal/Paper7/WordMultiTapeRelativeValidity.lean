import Paper7.WordMultiTapeRelativePadding

/-! The raw file is topologically well-formed on exactly the real
input wires and one constant-zero anchor, even for an empty input. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA

def Valid (base : ℕ) (gs : List Gate):=∀i : Fin gs.length,(gs.get i).x<base+i.val ∧ (gs.get i).y<base+i.val

theorem append_valid (a b : List Gate) (base : ℕ) (first_ : Valid base a) (second : Valid (base+a.length) b) : Valid base (a++b):=by
  intro i;by_cases h:i.val<a.length
  · have e : (a++b).get i = a.get ⟨i.val,h⟩:=List.getElem_append_left h
    rw [e];exact first_ _
  · have fits : i.val-a.length<b.length:=by have lim:=i.isLt;have len := List.length_append (as:=a) (bs:=b);omega
    let j : Fin b.length:=⟨i.val-a.length,fits⟩
    have e : (a++b).get i=b.get j:=List.getElem_append_right (Nat.le_of_not_gt h)
    rw [e];have ok:=second j;change _<(base+a.length)+(i.val-a.length) ∧ _<(base+a.length)+(i.val-a.length) at ok
    rw [show base+a.length+(i.val-a.length)=base+i.val from by omega] at ok;exact ok

theorem batch_valid (W : ℕ) (r : Interpreter.Row) (base : ℕ) (room : W≤base) : Valid base (batch W r):=by
  intro i
  have lim : i.val<W:=by simpa [batch] using i.isLt
  have at_ : (batch W r).get i=cell W r i.val:=by simp [batch]
  rw [at_];dsimp only [cell];split <;> dsimp only [gap] <;> omega

theorem layers_valid (W : ℕ) (rs : List Interpreter.Row) (base : ℕ) (room : W≤base) : Valid base (layers W rs):=by
  induction rs generalizing base with
  | nil=>intro i;exact Fin.elim0 i
  | cons r rs ih=>exact append_valid _ _ base (batch_valid W r base room) (ih _ (room.trans (Nat.le_add_right ..)))

theorem raw_valid (n W : ℕ) (rs : List Interpreter.Row) : Valid (n+1) (rawGates n W rs):=by
  apply append_valid
  · intro i;have elem : ((padding n W).get i)=zeroGate:=by simp [padding]
    rw [elem];change 0<n+1+i.val ∧ 0<n+1+i.val;omega
  · apply layers_valid;simp only [padding,List.length_replicate];omega

theorem contains_gates (gs : List Gate) : gs.length≤(file gs).length:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>change gs.length+1≤(record g++file gs).length;rw [List.length_append];simp only [record,List.length_append,List.length_replicate,List.length_cons,List.length_nil] ;omega

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.raw_valid
