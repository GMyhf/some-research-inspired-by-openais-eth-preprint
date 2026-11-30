import Paper7.DegreeThreePlaneSwapTables
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
private theorem raw_bends:∀(e:Fin 68)(i:Fin (bends e)),56≤offset e+i.val ∧ offset e+i.val<80 ∧
    bendAt (offset e+i.val)=e.val ∧ bendWhich (offset e+i.val)=i.val:=by decide
private theorem raw_lines:∀(e:Fin 68)(i:Fin (bends e+1)),lineStart e+i.val<92 ∧
    edgeAt (lineStart e+i.val)=e.val ∧ edgeWhich (lineStart e+i.val)=i.val:=by decide
private theorem pos_val (v:Fin 56):(position (.inl v)).val=v.val:=by
  change v.val%80=v.val;exact Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (by decide))
private theorem bend_val (e:Fin 68) (i:Fin (bends e)):(position (.inr ⟨e,i⟩)).val=offset e+i.val:=
  Nat.mod_eq_of_lt (raw_bends e i).2.1
theorem p_inj:Function.Injective position:=by
  rintro (u|⟨e,i⟩) (v|⟨f,j⟩) eq
  · have h:=congrArg Fin.val eq;rw [pos_val,pos_val] at h;exact congrArg Sum.inl (Fin.ext h)
  · have h:=congrArg Fin.val eq;rw [pos_val,bend_val] at h
    have lo:=(raw_bends f j).1;have hi:=u.isLt;omega
  · have h:=congrArg Fin.val eq;rw [pos_val,bend_val] at h
    have lo:=(raw_bends e i).1;have hi:=v.isLt;omega
  · have h:=congrArg Fin.val eq;rw [bend_val,bend_val] at h
    have a:=congrArg bendAt h;have b:=congrArg bendWhich h
    rw [(raw_bends e i).2.2.1,(raw_bends f j).2.2.1] at a
    rw [(raw_bends e i).2.2.2,(raw_bends f j).2.2.2] at b
    have same:e=f:=Fin.ext a;subst f
    have same:i=j:=Fin.ext b;subst j;rfl
private theorem line_val (e:Fin 68) (i:Fin (bends e+1)):(number ⟨e,i⟩).val=lineStart e+i.val:=
  Nat.mod_eq_of_lt (raw_lines e i).1
theorem e_inj:Function.Injective number:=by
  rintro ⟨e,i⟩ ⟨f,j⟩ eq
  have h:=congrArg Fin.val eq;rw [line_val,line_val] at h
  have a:=congrArg edgeAt h;have b:=congrArg edgeWhich h
  rw [(raw_lines e i).2.1,(raw_lines f j).2.1] at a
  rw [(raw_lines e i).2.2,(raw_lines f j).2.2] at b
  have same:e=f:=Fin.ext a;subst f
  have same:i=j:=Fin.ext b;subst j;rfl
private theorem allEnds:∀(e:Fin 68)(i:Fin (bends e+1)),segments.src (number ⟨e,i⟩)=position (start graph bends ⟨e,i⟩) ∧
    segments.dst (number ⟨e,i⟩)=position (stop graph bends ⟨e,i⟩):=by decide
theorem ends (i:Arc bends):segments.src (number i)=position (start graph bends i) ∧
    segments.dst (number i)=position (stop graph bends i):=allEnds i.1 i.2
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.ends
