import Paper7.AlgebraPermissionRightMarkedRead
import Paper7.AlgebraPermissionLucasFile

/-! An ordinary transducer starts on the complete marked binary reply.
The Pascal table and marker have no input fields. -/
namespace Paper7.PermissionRightMarkedFile
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages Preparation ReductionLanguages
abbrev T:=Term 4
def s:T:=.var 0
def mesh:T:=.var 1
def k:T:=.var 2
def n:T:=.var 3
def dims (S L K N:ℕ):Fin 4→ℕ:=![S,L,K,N]
def base:=PermissionRightMarkedRead.p s
def file:=PermissionRightMarkedRead.program s mesh k (.constant 0) base
def out:=PermissionRightMarkedRead.output s mesh k base
def sizeT:=n.plus (.constant 1)
def source (a p K N:ℕ) (x:Word p):Input:=RawFamily.binarySource (by decide:4≤252) (dims (p-1) (2^a) K N) (encode p x)

theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C e:ℕ,
    PrintsWithin Q o f (fun x=>C*(x+1)^e) ∧ ∀(a p K N:ℕ) (x:Word p) (y:ℤ),0<p → N≤2^a →
      2*((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker a)).natAbs<2^p →
      x=(((2:ℤ)^K*(y*PermissionRightMarkerFactor.marker a):ℤ):Word p) →
      Fields.bits (f (source a p K N x))=BitStream.low (N+1) (y:ZMod (PermissionUniversalDecode.modulus a)).val []:=by
  obtain ⟨Q,o,f,C,e,time,read⟩:=PermissionExposedSliceFile.ordinary file (by decide) out sizeT
  refine ⟨Q,o,f,C,e,time,?_⟩;intro a p K N x y pos fit small nominal
  obtain ⟨S,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  let v:=dims S (2^a) K N;let xs:=encode (S+1) x;let m:=memory xs
  let W:=(PermissionRightMarkedRead.width s mesh).eval v
  have input:view m 0 (S+1)=xs:=by have h:=memory_view xs;rw [show xs.length=S+1 from encode_length _] at h;exact h
  have data:=PermissionRightMarkedRead.computed s mesh k (.constant 0) base v m a y rfl small (by change 0+(S+1)≤S+1;omega)
    (input.trans (congrArg (encode (S+1)) nominal))
  have width:W=S+2^a*8+3+1:=by simp only [W,PermissionRightMarkedRead.width,PermissionRightMarkedRead.level,
    PermissionRightMarkedRead.p,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
  have w:N+1≤W:=by omega
  exact (read v xs).trans (PermissionLucasFile.prefix_ _ _ W (N+1) _ w data)

theorem length (a p K N:ℕ) (x:Word p) (pos:0<p):
    (source a p K N x).1=(2*p+2^a+K+N)*8:=by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dims,encode_length];ring

#print axioms ordinary
#print axioms length
end Paper7.PermissionRightMarkedFile
