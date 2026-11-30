import Paper7.QuantumSamplerMassStage
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeBinaryWords

/-! On the one branch keep the complementary mass by exact signed
coordinate subtraction. Neither branch launches an extra contraction. -/
noncomputable section
namespace Paper7.QuantumMassStage
open NativeBinary NativeMonicHorner NativeDfsControl.Files QuantumSurd
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def wT:Term 1:=.var 0
def block (n:ℕ):Term 1:=(Term.constant n).times wT
def pairFile (w:ℕ) (x y:ℤ):=encode w (x:FinitePrecision.Word w)++encode w (y:FinitePrecision.Word w)
theorem subr:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
    ∀(w:ℕ) (x y:ℤ),Fields.bits (f (RawFamily.binarySource (by decide:1≤252) (fun _=>w) (pairFile w x y)))=
      encode w ((x-y:ℤ):FinitePrecision.Word w):=by
  let P:=subTemplate wT (.constant 0) wT (block 2) (block 4)
  obtain ⟨D,o,f,A,e,clk,read_⟩:=PermissionExposedSliceFile.ordinary P (by decide) (block 3) wT
  refine ⟨D,o,f,A,e,clk,?_⟩;intro w x y
  let v:=fun _:Fin 1=>w;let m:=memory (pairFile w x y)
  obtain ⟨l,r⟩:=view_split m 0 (encode w (x:FinitePrecision.Word w)) (encode w (y:FinitePrecision.Word w)) (memory_view _)
  rw [encode_length] at l;rw [encode_length,encode_length,Nat.zero_add] at r
  have val:=word_sub w 0 w (2*w) (4*w) m (x:FinitePrecision.Word w) (y:FinitePrecision.Word w) (by omega) (by omega) (by omega) l r
  rw [←Int.cast_sub,show 2*w+w=3*w by omega] at val
  have out:=read_ v (pairFile w x y)
  simp only [P,sub_template,block,Term.times_value,wT,Term.eval] at out
  exact out.trans val
theorem subtract {α:Type u} (src:α→List Bool) (w:α→ℕ) (x y:α→ℤ) (pw:Prints src (fun a=>tally (w a)))
    (px:Prints src (fun a=>encode (w a) (x a:FinitePrecision.Word (w a))))
    (py:Prints src (fun a=>encode (w a) (y a:FinitePrecision.Word (w a)))):
    Prints src (fun a=>encode (w a) ((x a-y a:ℤ):FinitePrecision.Word (w a))):=by
  have framed:=frame src (by decide:1≤252) (fun a _=>w a) (fun a=>pairFile (w a) (x a) (y a)) (fun _=>pw) (px.append py)
  obtain ⟨D,o,f,A,e,clk,val⟩:=subr
  exact framed.raw clk (fun a=>val (w a) (x a) (y a))
theorem coord_sub (p a:Pair) (j:Fin 4):coords (sub p a) j=coords p j-coords a j:=by
  fin_cases j <;>simp [coords,sub];ring
theorem four (w:ℕ) (c:Fin 4→ℤ):
    coefficients w 3 c=encode w (c 0:FinitePrecision.Word w)++(encode w (c 1:FinitePrecision.Word w)++
      (encode w (c 2:FinitePrecision.Word w)++encode w (c 3:FinitePrecision.Word w))):=by
  simp [coefficients,NativeMoment.blocks,extension,show List.range 4=[0,1,2,3] from rfl]
def next (bit:Bool) (p a:Pair):=if bit then sub p a else a
theorem updated (bit:Bool):Prints Stage.file (fun z=>nums (z.H+1) (next bit z.p z.a)):=by
  let w:=fun z:Stage=>z.H+1+1;let src:=copy Stage.file;let cap:=src.first.tallyAdd (constant Stage.file (tally 1))
  let pw:=cap.tallyAdd (constant Stage.file (tally 1))
  let p:=src.second.second.first;let a:=src.second.second.second
  have out (j:Fin 4):Prints Stage.file (fun z=>encode (w z) (coords (next bit z.p z.a) j:FinitePrecision.Word (w z))):=by
    let par:=project Stage.file Stage.kp w Stage.p j p pw (fun z=>z.pcap j)
    let child:=project Stage.file Stage.ka w Stage.a j a pw (fun z=>z.acap j)
    cases bit with
    | false=>exact child
    | true=>
      apply (subtract Stage.file w (fun z=>coords z.p j) (fun z=>coords z.a j) pw par child).congr
      intro z;rw [←coord_sub];rfl
  apply cap.both
  exact ((out 0).append ((out 1).append ((out 2).append (out 3)))).congr (fun z=>(four (w z) (coords (next bit z.p z.a))).symm)
#print axioms updated
end Paper7.QuantumMassStage
end
