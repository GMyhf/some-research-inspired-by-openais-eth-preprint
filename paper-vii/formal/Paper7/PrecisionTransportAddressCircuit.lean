import Paper7.NativeBooleanUniformCompiler
import Paper7.NativeValueAllAddressed
import Paper7.NativeValueTotalFile

/-! On the original numerical address input, two division-free integer
outputs encode the data bits and their occupancy bits. They distinguish
empty outputs and trailing zeroes. The templates are printed from the
decider's public transition table before the input literals are seen. -/
noncomputable section
namespace Paper7.NativeValueOracle.AddressCircuit
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter
open ReductionLanguages CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open NativeBoolean NativeDfsControl.Files
open scoped Classical
abbrev clock_ (A e:ℕ):=Fixed.polynomial A e
abbrev width_ (A e n:ℕ):=(Tableau.outputWidth (clock_ A e)).eval (Fixed.values n)
abbrev circuit (D:Decider) (o:Fin D.k) (A e:ℕ) (b:Fin 2) (n:ℕ):=
  Tableau.description D.machine D.control (clock_ A e) o b n
def integer (C:Description) (x:Fin C.inputs→Bool):ℤ:=NativeBoolean.run C.body (NativeBoolean.initial (R:=ℤ) (inputPorts C.inputs) x) 0
def track (W:ℕ) (y:Input) (b:Fin 2):Fin W→Bool:=fun j=>RawWriter.sourceCell y j.val b
theorem physical (D:Decider) (o:Fin D.k) (A e:ℕ) (b:Fin 2) (x:Input):
    integer (circuit D o A e b x.1) x.2=
    (FiniteThreshold.number (fun j:Fin (width_ A e x.1)=>(run D.machine (D.initial x) (A*(x.1+1)^e)).tape o j.val b):ℕ):=by
  have q:=Tableau.description_value (R:=ℤ) D.machine D.control (clock_ A e) o b x.1 x.2
  apply q.trans;apply congrArg (fun z:ℕ=>(z:ℤ));apply congrArg FiniteThreshold.number;funext j
  change (WordSimulation.MultiTape.run D.machine (D.initial x) ((clock_ A e).eval (Fixed.values x.1))).tape o j.val b=_
  rw [Fixed.polynomial_value]
def Addressed (S:Addresses.Family):Prop:=∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀z:S.Index,
  let x:=Fields.word (S.source z);let y:=Fields.word (S.value z)
  y.1≤x.1+A*(x.1+1)^e ∧ ∀b:Fin 2,
    integer (circuit D o A e b x.1) x.2=(FiniteThreshold.number (track (width_ A e x.1) y b):ℕ)
theorem of_machine {S:Addresses.Family} (h:S.FP):Addressed S:=by
  obtain ⟨D,o,f,A,e,printed,correct⟩:=h
  refine ⟨D,o,A,e,?_⟩;intro z;let x:=Fields.word (S.source z);let y:=Fields.word (S.value z)
  have real:Decoder.At D o x y (A*(x.1+1)^e):=by change Decoder.At D o x (Fields.word (S.value z)) _;rw [←correct z];exact printed x
  have cap:=Decoder.size real
  obtain ⟨t,ht,halt,_,cells⟩:=real
  have pad:run D.machine (D.initial x) (A*(x.1+1)^e)=run D.machine (D.initial x) t:=by
    rw [←Nat.add_sub_of_le ht,run_add,stopped_padding D _ halt]
  refine ⟨cap,fun b=>?_⟩;rw [physical,show Fields.word (S.source z)=x from rfl,pad]
  simp only [cells];rfl
theorem to_machine {S:Addresses.Family} (h:Addressed S):S.FP:=by
  obtain ⟨D,o,A,e,correct⟩:=h
  have out:Prints S.source (fun z=>Capped.wordAt D o A e (Fields.word (S.source z))):=by
    simpa only [Function.comp_def,Fields.bits_word] using (Capped.all_inputs D o A e).reindex (fun z=>Fields.word (S.source z))
  apply out.congr;intro z
  let x:=Fields.word (S.source z);let y:=Fields.word (S.value z);let t:=A*(x.1+1)^e
  have lim:width_ A e x.1=t+x.1+1:=by unfold width_ clock_;rw [Tableau.output_width,Fixed.polynomial_value]
  have same (b:Fin 2) (j:ℕ) (range:j<x.1+t):
      (run D.machine (D.initial x) t).tape o j b=RawWriter.sourceCell y j b:=by
    have h:=correct z;dsimp only at h
    have both:integer (circuit D o A e b x.1) x.2=(FiniteThreshold.number (track (width_ A e x.1) y b):ℕ):=h.2 b
    rw [physical] at both
    have n:=FiniteThreshold.number_injective (width_ A e x.1) (Int.ofNat_inj.mp both)
    exact congrFun n ⟨j,by omega⟩
  calc
    _=(List.range (x.1+t)).flatMap (fun j:ℕ=>if RawWriter.sourceCell y (j:ℤ) 1 then [RawWriter.sourceCell y (j:ℤ) 0] else []):=by
      unfold Capped.wordAt;apply List.flatMap_congr;intro j hj
      change (if (run D.machine (D.initial x) t).tape o j 1 then [(run D.machine (D.initial x) t).tape o j 0] else [])=_
      rw [same 1 j (List.mem_range.mp hj),same 0 j (List.mem_range.mp hj)]
    _=Fields.bits y:=Capped.collect_source y _ (correct z).1
    _=_:=Fields.bits_word _
theorem three_way (S:Addresses.Scope) (T:Addresses.SourceTables S):
    (CountsInFP↔S.all.FP) ∧ (S.all.FP↔Addressed S.all) ∧ (Addressed S.all↔CountsInFP):=
  let first: S.all.FP↔CountsInFP:=Addresses.all_iff S T
  let second:S.all.FP↔Addressed S.all:=⟨of_machine,to_machine⟩
  ⟨first.symm,second,second.symm.trans first⟩
end Paper7.NativeValueOracle.AddressCircuit
#print axioms Paper7.NativeValueOracle.AddressCircuit.three_way
