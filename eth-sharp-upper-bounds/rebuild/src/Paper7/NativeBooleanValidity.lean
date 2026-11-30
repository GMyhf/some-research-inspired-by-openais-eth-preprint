import Paper7.NativeBooleanPacking
import Paper7.WordMultiTapeRelativeValidity

/-! Every printed reference points to a real earlier arithmetic wire.
The input bank contains eighteen fan-out copies of each original bit
and eighteen copies of the one public zero anchor. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape

def Op.Within (bound : ℕ) : Op→Prop
  | .constant _=>True
  | .add x y | .sub x y | .mul x y=>x<bound ∧ y<bound

def Valid (base : ℕ) (ops : List Op) : Prop:=
  ∀i : Fin ops.length,(ops.get i).Within (base+i.val)

theorem valid_append (xs ys : List Op) (base : ℕ) (a : Valid base xs)
    (b : Valid (base+xs.length) ys) : Valid base (xs++ys) := by
  intro i
  by_cases h:i.val<xs.length
  · have at_ : (xs++ys).get i=xs.get ⟨i.val,h⟩:=List.getElem_append_left h
    rw [at_]
    exact a _
  · have fits : i.val-xs.length<ys.length := by
      have lim : i.val<xs.length+ys.length := by simpa only [List.length_append] using i.isLt
      omega
    let j : Fin ys.length:=⟨i.val-xs.length,fits⟩
    have at_ : (xs++ys).get i=ys.get j:=List.getElem_append_right (Nat.le_of_not_gt h)
    rw [at_]
    have bound : base+i.val=(base+xs.length)+j.val := by dsimp [j];omega
    rw [bound]
    exact b j

theorem expand_valid (base : ℕ) (g : RelativeSSA.Gate) (x : g.x<base) (y : g.y<base) :
    Valid (18*base) (expand g) := by
  intro i
  change Fin 18 at i
  fin_cases i <;> simp only [expand,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,
    Op.Within] <;> omega

theorem compile_valid (base : ℕ) (gs : List RelativeSSA.Gate) (valid : RelativeSSA.Valid base gs) :
    Valid (18*base) (compile gs) := by
  induction gs generalizing base with
  | nil=>intro i;exact Fin.elim0 i
  | cons g gs ih=>
    have head:=valid ⟨0,by simp⟩
    change g.x<base+0 ∧ g.y<base+0 at head
    have rest : RelativeSSA.Valid (base+1) gs := by
      intro j
      have h:=valid ⟨j.val+1,by simp only [List.length_cons];omega⟩
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j.val] using h
    apply valid_append
    · exact expand_valid base g (by simpa using head.1) (by simpa using head.2)
    · have h:=ih (base+1) rest
      simpa only [expand_length,Nat.mul_add,Nat.mul_one] using h

theorem pack_rows_valid (base offset : ℕ) (positive : 1≤offset) (positions : List ℕ)
    (inside : ∀i∈positions,18*i<base) : Valid (base+offset) (packRows offset positions) := by
  induction positions generalizing offset with
  | nil=>intro i;exact Fin.elim0 i
  | cons j js ih=>
    have bound:=inside j List.mem_cons_self
    apply valid_append
    · intro i
      change Fin 2 at i
      fin_cases i <;> simp only [List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,Op.Within] <;> omega
    · have h:=ih (offset+2) (by omega) (fun i hi=>inside i (List.mem_cons_of_mem _ hi))
      simpa only [List.length_cons,List.length_nil,Nat.add_assoc] using h

theorem pack_valid (base : ℕ) (positions : List ℕ) (inside : ∀i∈positions,18*i<base) :
    Valid base (pack positions) := by
  change Valid base ([Op.constant false]++packRows 1 positions)
  apply valid_append
  · intro i;fin_cases i;trivial
  · exact pack_rows_valid base 1 le_rfl positions inside

theorem complete_valid (base : ℕ) (gs : List RelativeSSA.Gate) (valid : RelativeSSA.Valid base gs)
    (positions : List ℕ) (inside : ∀i∈positions,i<base+gs.length) :
    Valid (18*base) (complete gs positions) := by
  apply valid_append
  · exact compile_valid base gs valid
  · apply pack_valid
    intro i hi
    rw [compile_length]
    have h:=Nat.mul_lt_mul_of_pos_left (inside i hi) (by decide : 0<18)
    simpa only [Nat.mul_add] using h

#print axioms complete_valid

end Paper7.NativeBoolean
