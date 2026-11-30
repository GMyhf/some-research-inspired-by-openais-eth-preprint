import Paper7.NativeArithmeticTransposeMachine

/-! A full snapshot of the transposer is available at the same
physical halt. Counter origins and every track of the output are
retained for subsequent ordinary-machine composition. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt NativeBoolean

def media (D : Description):=Fold.Replay.snapshot (controlBits secondPass) alphabet physicalBit false secondPass D.write D.write.length (resultStore D)

theorem end_head (D : Description) (k : Key) : (media D).head (parameterTape k)=(k.get (finalData D):ℤ):=
  (store_position D _).trans (congrArg (fun n : ℕ=>(n:ℤ)) (parameterValue D k))
theorem count_head (D : Description) : (media D).head inputCountTape=(D.inputs:ℤ):=
  (store_position D _).trans (congrArg (fun n : ℕ=>(n:ℤ)) (sizeValue D))
theorem output_head (D : Description) : (media D).head outputTape=(served D).length:=by
  simp [media,outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.state,Store.atPC];rfl
theorem output_data (D : Description) (z : ℤ) : (media D).tape outputTape z=physicalBit (Streaming.sym false (served D) z):=by
  simp [media,outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.driver,Fold.compiler,Fold.state,Store.atPC];rfl
theorem origin_data (D : Description) (i : Fin wholeSize) (z : ℤ) (h : Fin 7) :
    (media D).tape (cell i) z h=decide (z=0):=by
  simp [media,cell,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.driver,Fold.tapes,Fold.letters,Fold.compiler,origin]

theorem full_halt (D : Description) : ∃t,t≤clock.eval D.write.length ∧
    let R:=MultiTape.run machine (boot D.write) t
    R.head=(media D).head ∧ R.tape=(media D).tape ∧ machine.table.get (code (read R))=none:=by
  obtain ⟨⟨n,hn,one⟩,⟨m,hm,two⟩⟩:=passes D
  obtain ⟨t,ht,heads,data,stop⟩:=Fold.Replay.physical (controlBits firstPass) (controlBits secondPass) alphabet physicalBit false bit_blank
    firstPass secondPass (control_fits _) (control_fits _) D.write one two
  exact ⟨t,by rw [clock_value];omega,heads,data,stop⟩

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.full_halt
