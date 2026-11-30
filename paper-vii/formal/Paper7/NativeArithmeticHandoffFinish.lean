import Paper7.NativeArithmeticHandoffPaint

/-! At the physical origins the adapter removes the three old counter
marks. The ordinary data head then walks to its dedicated origin track.
All parameter and data heads reach zero at the same actual halt. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape Streaming

theorem clean_step (ns : Fin 3→ℕ) (fs xs : List Bool) :
    MultiTape.step machine (settled ns fs xs)=rewinding ns fs xs (fs++xs).length:=by
  let C:=settled ns fs xs
  have zeros : moving (read C)=fun _=>false:=by
    funext i;simp [C,settled,moving,selected,cfg,parameter_origin]
  have hit : command (read C)=some (clean (read C)):=by
    unfold command;rw [show decode (reg (read C))=.walk from control_read ..,zeros];simp
  rw [fetch_step C _ hit]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change _+displacement 1=_;rw [show displacement 1=0 from rfl,add_zero];rfl
  · apply group_ext
    · intro i;funext z h
      simp only [C,clean,peek_letter,settled,cfg,group_param,Nat.cast_zero]
      have result:=discard_origin (ns i) z h
      by_cases eq:z=0
      · subst z;exact result
      · simpa only [if_neg eq] using result
    · funext z h;simp only [C,clean,peek_letter,settled,cfg,group_x]
      split_ifs with eq <;> simp [eq]
    · funext z h;simp only [C,clean,peek_letter,settled,cfg,group_y]
      split_ifs with eq <;> simp [eq]

theorem back_step (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) :
    MultiTape.step machine (rewinding ns fs xs (j+1))=rewinding ns fs xs j:=by
  let C:=rewinding ns fs xs (j+1)
  have hit : command (read C)=some (back (read C)):=by
    unfold command;rw [show decode (reg (read C))=.rewind from control_read ..]
    simp [selected,C,rewinding,cfg,matrixTape];omega
  rw [fetch_step C _ hit]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · apply group_ext
    · intro i;simp [C,back,rewinding,cfg,displacement]
    · simp [C,back,rewinding,cfg,displacement]
    · simp [C,back,rewinding,cfg,displacement]
  · funext i z h
    change (if z=C.head i then C.tape i (C.head i) h else C.tape i z h)=_
    by_cases eq:z=C.head i
    · subst z;rw [if_pos rfl];rfl
    · rw [if_neg eq];rfl

theorem rewind_run (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) :
    MultiTape.run machine (rewinding ns fs xs j) j=rewinding ns fs xs 0:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [show j+1=1+j from by omega,RecordSource.Printer.run_add]
    change MultiTape.run machine (MultiTape.step machine (rewinding ns fs xs (1+j))) j=_
    rw [show 1+j=j+1 from by omega,back_step,ih]

theorem stopped (ns : Fin 3→ℕ) (fs xs : List Bool) :
    machine.table[code (read (rewinding ns fs xs 0))]=none:=by
  rw [fetched,command,show decode (reg (read (rewinding ns fs xs 0)))=.rewind from control_read ..]
  simp [selected,rewinding,cfg,matrixTape]

def cost (ns : Fin 3→ℕ) (fs xs : List Bool):=2*peak ns+1+(fs++xs).length
theorem handoff (ns : Fin 3→ℕ) (fs xs : List Bool) (size : ns 0=xs.length) :
    let C:=MultiTape.run machine (ready ns fs xs 0) (cost ns fs xs)
    C=rewinding ns fs xs 0 ∧ machine.table[code (read C)]=none:=by
  have end_ : MultiTape.run machine (ready ns fs xs 0) (cost ns fs xs)=rewinding ns fs xs 0:=by
    rw [cost,RecordSource.Printer.run_add,MultiTape.run,advance_all ns fs xs size _ le_rfl,all_zero ns fs xs size,clean_step,rewind_run]
  exact ⟨end_,end_ ▸ stopped ns fs xs⟩

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.handoff
