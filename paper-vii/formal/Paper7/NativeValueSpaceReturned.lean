import Paper7.NativeValueSpaceExecution

/-! Complete variable-length output of a polynomial-time oracle
transducer is recovered from its ordinary simulated terminal window,
including final zero symbols. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape CircuitLanguages
  CircuitLanguages.Preparation Relativized ReductionLanguages MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem blank (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Files.Word) (j z:ℕ) (room:j≤z) (outside:x.length≤z)
    (o:Fin k) (b:Fin 2):(actual M A (Fields.word x) j).tape o (z:ℤ) b=false:=by
  induction j with
  | zero=>
    change (M.initial (Fields.word x)).tape o _ _=_
    rw [init_tape];simp [RawWriter.sourceCell,show ¬z<(Fields.word x).1 from Nat.not_lt.mpr outside]
  | succ j ih=>
    have lim:=head_limit M A (Fields.word x) j o
    have skip:(z:ℤ)≠(actual M A (Fields.word x) j).head o:=by omega
    rw [succ,physical]
    change (if (z:ℤ)=(actual M A (Fields.word x) j).head o then _ else _)=_
    rw [if_neg skip];exact ih (by omega)

theorem tape_scan (out:Files.Word) (i n:ℕ) (fits : out.length ≤ i + n):
    scan (fun z=>RawWriter.sourceCell (Fields.word out) (z:ℤ) 1)
      (fun z=>RawWriter.sourceCell (Fields.word out) (z:ℤ) 0) i n=out.drop i:=by
  induction n generalizing i with
  | zero=>change []=_;exact (List.drop_eq_nil_iff.mpr (by omega)).symm
  | succ n ih=>
    rw [scan]
    by_cases get:i<out.length
    · have read_:i<(Fields.word out).1:=get
      have mark:RawWriter.sourceCell (Fields.word out) (i:ℤ) 1=true:=by
        simp [RawWriter.sourceCell,read_,show ¬(i:ℤ)<0 by omega]
      have datum:RawWriter.sourceCell (Fields.word out) (i:ℤ) 0=out[i]:=by
        simp [RawWriter.sourceCell,show ¬(i:ℤ)<0 by omega,Fields.word,get]
      rw [mark,if_pos rfl,datum,ih (i+1) (by omega),List.getElem_cons_drop]
    · have no:¬i<(Fields.word out).1:=get
      simp [RawWriter.sourceCell,no,show ¬(i:ℤ)<0 by omega,List.drop_eq_nil_iff.mpr (show out.length ≤ i by omega)]

theorem extracted (M:Relativized.Machine q k) (A:Files.Word→Bool) (x out:Files.Word) (o:Fin k) (T R:ℕ)
    (fit:T≤R) (input_:x.length≤R) (written:∀z b,(actual M A (Fields.word x) T).tape o z b=RawWriter.sourceCell (Fields.word out) z b):
    Timed.word ⟨pack R (actual M A (Fields.word x) T),R,le_rfl⟩ o=out:=by
  have small:out.length≤R:=by
    by_contra! large
    have nothing:=blank M A x T R fit input_ o 1
    rw [written] at nothing
    simp [RawWriter.sourceCell,show R<(Fields.word out).1 from large] at nothing
    omega
  rw [actual_word]
  simp only [written]
  simpa only [List.drop_zero] using tape_scan out 0 R (by omega)

theorem result_file {α:Type} (A:Files.Word→Bool) (s v:α→Files.Word)
    (code:Relative A s v) (underlying:SpaceFile.Runs id (fun q=>[A q])):SpaceFile.Runs s v:=by
  obtain ⟨q,k,M,o,B,e,run_⟩:=code
  let T:=fun a=>B*((s a).length+1)^e+1
  let R:=radius s T
  let w:=fun a=>win M A s T a (T a)
  let ctx:=fun a=>(⟨w a,R a,le_rfl⟩:Timed q k)
  have clk:Prints s (fun a=>tally (T a)):=Capped.totalize (plus (mul (const s B)
    (BoundedSpace.constant_power e (plus (copy s).length_.computes (const s 1)))) (const s 1))
  have full:=simulated M A s T clk (fun _=>Nat.zero_lt_succ _) underlying
  have read_:=SpaceFile.then_ (SpaceFile.both (SpaceFile.ordinary (radius_file s T clk)) full)
    (SpaceFile.ordinary ((word_file o).reindex ctx))
  apply SpaceFile.congr read_;intro a
  obtain ⟨t,le,stop,_,written⟩:=run_ a
  have state_eq:actual M A (Fields.word (s a)) (T a)=actual M A (Fields.word (s a)) t:=by
    unfold actual;conv_lhs=>rw [show T a=t+(T a-t) by dsimp [T];omega,Relativized.Machine.execute_add,Relativized.Machine.stays _ _ _ _ _ stop]
  apply extracted M A (s a) (v a) o (T a) (R a)
  · dsimp [R,radius];omega
  · dsimp [R,radius];omega
  · rw [state_eq];exact written
end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.extracted
#print axioms Paper7.NativeValueOracle.SpaceWindow.result_file
