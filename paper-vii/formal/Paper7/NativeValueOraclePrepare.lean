import Paper7.NativeValuePrecision
import Paper7.NativePhysicalOraclePrep

/-! Relativized execution after an ordinary physical file producer,
charging both the producer and the length of the actual next input. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages

theorem Relative.reindex {α:Type u} {β:Type v} {A:Files.Word→Bool} {src out:α→Files.Word}
    (h:Relative A src out) (f:β→α):Relative A (src∘f) (out∘f):=by
  obtain ⟨q,k,M,o,C,e,ok⟩:=h
  exact ⟨q,k,M,o,C,e,fun a=>ok (f a)⟩

theorem Relative.before {α:Type u} {A:Files.Word→Bool} {src mid out:α→Files.Word}
    (ordinary:Prints src mid) (later:Relative A mid out):Relative A src out:=by
  obtain ⟨D,o,F,c,d,clock,correct⟩:=ordinary
  obtain ⟨q,k,M,z,B,b,run_⟩:=later
  obtain ⟨C,e,join⟩:=NativePhysicalSlots.File.before_oracle D o F c d clock M A B b
  refine ⟨_,_,Handoff.call D o M,Preparation.slot o z,C,e,?_⟩
  intro a
  obtain ⟨t,ht,halt,head,cells⟩:=run_ a
  have body:=join (Fields.word (src a)) t (by rw [correct];exact ht) (by rw [correct];exact halt)
  rw [correct] at body
  obtain ⟨s,hs,stopped,ports⟩:=body
  refine ⟨s,hs,stopped,(ports z).1.trans head,?_⟩
  intro j h;exact (congrArg (fun y=>y j h) (ports z).2).trans (cells j h)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.Relative.before
