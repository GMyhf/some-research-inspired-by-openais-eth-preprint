import Paper7.GlobalParityActualSamples
import Paper7.CircuitLanguageResidueInnerVerifier
import Paper7.CircuitLanguageWitness

/-! The original machine in a GB6 trial is an arbitrary ordinary
polynomial-clock verifier. It receives exactly its specified paired
source and its one original witness, with the original halting clock. -/
noncomputable section
namespace Paper7.GlobalParityOrdinary
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords GlobalParityRawSamples GlobalParityFourTrials GlobalParityDualSampling
open GlobalParityFilteredRequest GlobalParityActualSamples PermissionFixedPhysicalMap NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def M:Term 3:=.var 0
def P:Term 3:=.var 1
def N:Term 3:=.var 2
def y:Term 3:=P.plus N
def verifier (V:Verifier):Family 3:=ResidueInner.code V P N (.constant 0) P y
def args:Fin 3→Term 3:=Term.var
def values (i n a:ℕ):Fin 3→ℕ:=![width i,a,n]
def idle (I:Input) (w:ℕ) (i:ℕ):Datum M P:=
 ⟨values i w I.1,i,rfl,0,0,List.ofFn I.2,List.length_ofFn.symm⟩
theorem run_ (V:Verifier) (I:Input) (w i:ℕ) (s:Sample (tower i).K) (x:Fin w→Bool):
  accept (verifier V) args N y (paired (idle I w i) s) x=Witness.verify V I x:=by
  let v:=values i w I.1;let pre:=List.ofFn I.2;let ws:=List.ofFn x;let m:=memory (pre++ws)
  have lp:pre.length=I.1:=List.length_ofFn;have lw:ws.length=w:=List.length_ofFn
  have first:view m 0 I.1=List.ofFn I.2:=by
    simpa only [List.nil_append,List.length_nil,lp] using PermissionExposedInputFile.at_slice [] pre ws
  have rest:view m I.1 w=List.ofFn x:=by
    simpa only [List.append_nil,lp,lw] using PermissionExposedInputFile.at_slice pre ws []
  have f:ResidueSlices.rawBits m 0 I.1=I.2:=funext (view_field m 0 I.1 I.2 first)
  have g:ResidueSlices.rawBits m I.1 w=x:=funext (view_field m I.1 w x rest)
  have verified:=(ResidueInner.original V P N (.constant 0) P y v m (I.1+w) (by change 0+I.1≤I.1+w;omega) le_rfl le_rfl m (fun _ _=>rfl)).1
  change rows 0 m ((verifier V).rows v) (y.eval v)=_
  refine verified.trans ?_
  change (run V.decider.machine (V.decider.initial (ReductionLanguages.pair ⟨I.1,ResidueSlices.rawBits m 0 I.1⟩ (ResidueSlices.rawBits m I.1 w))) (V.time ⟨I.1,ResidueSlices.rawBits m 0 I.1⟩ w)).register V.decider.accept=_
  rw [f,g];rfl
def S (V:Verifier) (I:Input) (w:ℕ):=support (Witness.verify V I (m:=w))
theorem support_eq (V:Verifier) (I:Input) (w i:ℕ):
    support (accept (verifier V) args N y (idle I w i))=S V I w:=by
  apply congrArg support;funext x
  exact run_ V I w i (0,0) x
def RawPair (i:ℕ):=(Fin (width i)→Bool)×(Fin (width i)→Bool)
def datum (I:Input) (w i:ℕ) (r:RawPair i):Datum M P:=paired (idle I w i) (sampleEquiv i r)
theorem drawn (I:Input) (w i:ℕ) (r:RawPair i):pub (datum I w i r)=List.ofFn r.1++List.ofFn r.2++List.ofFn I.2:=by
  change GlobalParityFieldArithmetic.inputWord i (sampleEquiv i r).1++GlobalParityFieldArithmetic.dualBits (maskOf i (sampleEquiv i r).2)++_=_
  have z:(tower i).coords (sampleEquiv i r).1=(rawWord i).symm r.1:=(tower i).coords.apply_symm_apply _
  have b:maskOf i (sampleEquiv i r).2=(rawWord i).symm r.2:=(dualEquiv i).left_inv _
  have raw (a:Fin (width i)→Bool):List.ofFn (fun j=>QuadraticVerifier.RankReduction.Tape.bit ((rawWord i).symm a j))=List.ofFn a:=
    congrArg List.ofFn ((rawWord i).apply_symm_apply a)
  simp only [GlobalParityFieldArithmetic.inputWord,GlobalParityFieldArithmetic.dualBits,z,b,raw];rfl
structure SampleInput where
  source:Input
  witnessWidth:ℕ
  level:ℕ
  draw:RawPair level
def src (h:SampleInput):=NativeBoolean.ParameterStream.binarySource (by decide:3≤123) (values h.level h.witnessWidth h.source.1)
  (List.ofFn h.draw.1++List.ofFn h.draw.2++List.ofFn h.source.2)
theorem queried (V:Verifier):
    ∃f:SampleInput→Input,Computed src f ∧ ∀h,GlobalParityWholeRequest.Answers (f h)
      (answer (S V h.source h.witnessWidth) (sampleEquiv h.level h.draw)).val:=by
  obtain ⟨q,⟨D,p,C,e,m⟩,yes⟩:=GlobalParityActualSamples.uniform (verifier V) args (by decide) M P N y
  refine ⟨fun h=>q (datum h.source h.witnessWidth h.level h.draw),⟨D,p,C,e,?_⟩,?_⟩
  · intro h;have source_:GlobalParityFilteredRequest.sourceFile (by decide:3≤123) (datum h.source h.witnessWidth h.level h.draw)=src h:=by
      unfold GlobalParityFilteredRequest.sourceFile src;rw [drawn];rfl
    rw [←source_];exact m _
  · intro h;rw [←support_eq V h.source h.witnessWidth h.level];exact yes _ _
#print axioms queried
end Paper7.GlobalParityOrdinary
end
