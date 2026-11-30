import Paper7.NativeValueSpaceTripleFile
import Paper7.CircuitRaceInitial
import Paper7.GlobalParityClockedVerifier

/-! Accept iff the complete ordinary one-bit output is one. The actual
table reads that track; its extra step preserves both tapes and the
separate physical bound at every earlier clock. -/
namespace Paper7.NativeValueOracle.BoundedSpace
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def bitPort:Fin Decoder.Optional.bitMachine.k:=⟨0,by decide⟩

theorem bit_file (b:Bool):FileCall.Returns Decoder.Optional.bitMachine bitPort (Fields.word [b]) (Fields.word [b]) 1 1:=by
  let x:=Fields.word [b];let D:=Decoder.Optional.bitMachine;let C:=D.initial x
  have one:run D.machine C 1=applyAction (Decoder.Optional.instruction (read C)) C:=by
    change applyAction ((D.machine.table[code (read C)]).getD _) C=_
    have op:Decoder.Optional.table (read C)=some (Decoder.Optional.instruction (read C)):=rfl
    rw [show D.machine.table[code (read C)]=some (Decoder.Optional.instruction (read C)) from (Decoder.Optional.fetched C).trans op];rfl
  apply FileCall.from_clock
  refine ⟨(Decoder.Optional.bit_run x).1,?_,?_⟩
  · change (run D.machine C 1).head bitPort=0
    rw [one];rfl
  · intro z h
    change (run D.machine C 1).tape bitPort z h=_
    rw [one]
    change (if z=C.head bitPort then C.tape bitPort (C.head bitPort) h else C.tape bitPort z h)=_
    split
    · rename_i yes;rw [←yes];exact (CircuitRace.ordinary_initial_tape D [b] bitPort z h).trans (if_pos rfl)
    · exact (CircuitRace.ordinary_initial_tape D [b] bitPort z h).trans (if_pos rfl)

theorem bit_observed (D:Decider) (o:Fin D.k) (x:Input) (b:Bool) (t W:ℕ)
    (run_:FileCall.Returns D o x (Fields.word [b]) t W):
    let M:=call D o Decoder.Optional.bitMachine
    language (raw M x (M.k*(2*(max W 1)+1)))=b:=by
  let M:=call D o Decoder.Optional.bitMachine
  obtain ⟨v,_,completed⟩:=FileCall.executed D o Decoder.Optional.bitMachine bitPort x (Fields.word [b]) (Fields.word [b]) t 1 W 1 run_ (bit_file b)
  have observed:=GlobalParityClockedVerifier.read_bit (D:=D) (o:=o) (x:=x) (b:=b) (T:=t)
    ⟨t,le_rfl,run_.1,run_.2.1,run_.2.2.1⟩
  obtain ⟨u,_,stop,data⟩:=observed
  have end_:M.stopped (at_ M x v):=completed.1
  have value:(at_ M x v).register M.accept=b:=by
    change (run M.machine (M.initial x) v).register M.accept=b
    rw [terminal_equal M (M.initial x) v u end_ stop];exact data
  apply Bool.eq_iff_iff.mpr
  rw [answered]
  constructor
  · rintro ⟨j,_,halt,yes⟩
    have same:=terminal_equal M (M.initial x) j v halt end_
    change (run M.machine (M.initial x) j).register M.accept=true at yes
    rw [same] at yes;exact value.symm.trans yes
  · intro yes
    exact ⟨v,scanned_cells M x v (max W 1) completed.2.2.2,end_,value.trans yes⟩
end Paper7.NativeValueOracle.BoundedSpace
#print axioms Paper7.NativeValueOracle.BoundedSpace.bit_file
#print axioms Paper7.NativeValueOracle.BoundedSpace.bit_observed
