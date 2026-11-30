import Paper7.GlobalParityModulusMenu
import Paper7.CircuitLanguageDecoderValidity
import Paper7.CircuitLanguageResidueVerifierRows

/-! Convert a polynomial ordinary computation on the promised source
words into a globally clocked verifier. A uniform ordinary transducer
evaluates the real machine's accept register at the promised cutoff
on every input, including arbitrary malformed files. -/
namespace Paper7.GlobalParityClockedVerifier
open GlobalParityModulusMenu NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def timed (D:Decider) (A e:ℕ) (x:Input) : Bool :=
  (run D.machine (D.initial x) (A*(x.1+1)^e)).register D.accept

theorem simulated (D:Decider) (A e:ℕ) : Prints (fun x:Input=>Fields.bits x) (fun x=>[timed D A e x]) := by
  let src:=fun x:Input=>Fields.bits x
  let ns:=fun x:Input=>fun _:Fin 1=>x.1
  let L:Term 1:=.var 0
  let T:=GlobalParityTrialHeader.budget A e L
  have fields (j:Fin 1):Prints src (fun x=>tally (ns x j)) :=
    (copy src).length_.congr (fun _=>congrArg tally List.length_ofFn)
  have start:=frame src (by decide:1≤252) ns src fields (copy src)
  let F:=UniformTableau.program D.machine D.control L T
  obtain ⟨B,o,f,H,d,clock,got⟩:=PermissionExposedSliceFile.ordinary F (by decide) (ResidueTableau.resultCell D L T) (.constant 1)
  apply start.raw clock;intro x
  apply (got (ns x) (src x)).trans
  let v:=ns x;let m:=memory (src x)
  have source (j:Fin (L.eval v)) : m j.val=x.2 j := GlobalParityBareModulusData.read_random x.2 j
  have result:=ResidueTableau.bit D L T v m x.2 source
  have time : T.eval v=A*(x.1+1)^e := GlobalParityTrialHeader.budget_ A e L v
  change [rows 0 m (F.rows v) ((ResidueTableau.resultCell D L T).eval v)]=[timed D A e x]
  rw [show F=UniformTableau.program D.machine D.control L T from rfl,result,time];rfl

def Ends (D:Decider) (x:Input) (b:Bool) (T:ℕ) :=
  ∃t≤T,let s:=run D.machine (D.initial x) t;D.stopped s ∧ s.register D.accept=b

theorem read_bit {D:Decider} {o:Fin D.k} {x:Input} {b:Bool} {T:ℕ} (p:Decoder.At D o x (Fields.word [b]) T) :
    Ends (call D o Decoder.Optional.bitMachine) x b (T+2) := by
  obtain ⟨u,le,halt,head,cells⟩:=p
  have bit_:=Decoder.Optional.bit_run (Fields.word [b])
  obtain ⟨h,cap,done,value⟩:=called D o Decoder.Optional.bitMachine x [b] u 1 halt head cells bit_.1
  refine ⟨h,by omega,done,value.trans (bit_.2.trans ?_)⟩
  exact Decoder.Optional.first b []

theorem capped {D:Decider} {b:Bool} {A e:ℕ} {x:Input} (p:Ends D x b (A*(x.1+1)^e)) :
    timed D A e x=b := by
  obtain ⟨u,le,halt,value⟩:=p
  unfold timed;rw [←Nat.add_sub_of_le le,run_add,stopped_padding D _ halt];exact value

theorem verifier {s:T→List Bool} {b:T→Bool} (p:Exec s (fun t=>[b t])) :
    ∃V:Verifier,∀t,Accepts V.decider (Fields.word (s t)) ↔ b t=true := by
  obtain ⟨D,o,A,d,result⟩:=p
  let E:=call D o Decoder.Optional.bitMachine
  have correct (t:T) : timed E (A+2) d (Fields.word (s t))=b t := by
    obtain ⟨u,le,halt,value⟩:=read_bit (result t)
    apply capped;refine ⟨u,?_,halt,value⟩
    change u≤A*((Fields.word (s t)).1+1)^d+2 at le
    rw [Nat.add_mul];have pos:0<((Fields.word (s t)).1+1)^d:=pow_pos (Nat.succ_pos _) _;omega
  have all_:=GlobalParityModulusMenu.printed (simulated E (A+2) d)
  simp only [Exec,Fields.word_bits] at all_
  obtain ⟨H,a,K,f,sim⟩:=all_
  let R:=call H a Decoder.Optional.bitMachine
  have fin (x:Input) : Ends R x (timed E (A+2) d x) ((K+2)*(x.1+1)^f) := by
    obtain ⟨u,le,halt,value⟩:= read_bit (sim x)
    change u≤K*(x.1+1)^f+2 at le
    refine ⟨u,?_,halt,value⟩;rw [Nat.add_mul];have pos:0<(x.1+1)^f:=pow_pos (Nat.succ_pos _) _;omega
  let compiled:Verifier:=⟨R,K+2,f,fun x=>by obtain ⟨u,le,h,_⟩:=fin x;exact ⟨u,le,h⟩⟩
  refine ⟨compiled,?_⟩;intro t
  obtain ⟨u,_,h,v⟩:=fin (Fields.word (s t))
  rw [correct t] at v
  constructor
  · rintro ⟨w,done,yes⟩
    have eq:=terminal_equal R _ w u done h
    rw [show compiled.decider=R from rfl,eq,v] at yes;exact yes
  · intro yes;exact ⟨u,h,v.trans yes⟩

#print axioms verifier
end Paper7.GlobalParityClockedVerifier
