import Paper7.QuantumDoubledNames
import Paper7.QuantumOriginalGeometryFile
import Paper7.QuantumShiftedTests

/-! The original Boolean measurement mask and the unchanged circuit
form one bare input. The machine keeps those mask bits and copies the
actual circuit into a clean workspace before computing all its
incidences; the public wire count comes from the first real delimiter. -/
namespace Paper7.QuantumMeasuredSource
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumEndpointBank
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized Counter ReductionLanguages
def bits (J:Finset (Fin n)):=List.ofFn (fun i=>decide (i∈J))
def bytes (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=Tagged.pairWord (bits J) (write gs x z)
def start (n:Term k):Term k:=((Term.constant 2).times n).plus (.constant 1)
def len (T n:Term k):Term k:=T.minus (start n)
def bank (l:Term k):Term k:=Family.Window.term (fun _:Fin 1=>l) QuantumEndpointBank.bound
def stop (T n:Term k):Term k:=T.plus (bank (len T n))
def load (T n:Term k):Family k:=let l:=len T n
  NativeFamilySubcall.code shared (fun _=>l) l (start n) T (bank l)
theorem layout (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let b:=bytes gs x z J;let raw:=write gs x z;let m:=memory b
    b.length=2*n+1+raw.length ∧ view m (2*n+1) raw.length=raw ∧
      (∀i:Fin n,m (n+1+i.val:ℕ)=decide (i∈J)) ∧ ∀j,NativeUnaryHeader.headed m j↔j=n:=by
  let raw:=write gs x z;let mask:=bits J;let b:=bytes gs x z J;let p:=Fields.unary n
  have lm:mask.length=n:=List.length_ofFn;have lp:p.length=n+1:=by simp [p,Fields.unary]
  have form:b=p++mask++raw:=by change Fields.unary mask.length++(mask++raw)=_;rw [lm,List.append_assoc]
  have pre:(p++mask).length=2*n+1:=by rw [List.length_append,lp,lm];omega
  have got:view (memory b) (2*n+1) raw.length=raw:=by
    simpa only [form,←pre,List.append_nil] using PermissionExposedInputFile.at_slice (p++mask) raw []
  have view_:view (memory b) (n+1) n=mask:=by
    simpa only [form,lp,lm] using PermissionExposedInputFile.at_slice p mask raw
  refine ⟨by change b.length=_;rw [form,List.length_append,pre],got,fun i=>view_field _ _ _ _ view_ i,?_⟩
  intro j;change NativeUnaryHeader.headed (memory b) j↔_
  simpa only [form,p,Fields.unary,List.append_assoc,List.cons_append,List.nil_append] using NativeUnaryHeader.unique_ j n (mask++raw)
#print axioms layout
end Paper7.QuantumMeasuredSource
