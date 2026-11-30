import Paper7.GlobalParityParameterFrame
import Paper7.NativeDfsFileArguments

/-! The ordinary seven-track query frame is assembled byte-for-byte from
the individually computed unary fields and one computed payload. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl.Files NativeBoolean.ParameterStream WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def token (hk:k≤123) (t:RawFamily.Token (k+1)):=List.ofFn ((alphabet (show k+1≤124 by omega)).put (some t))
theorem token_stream (hk:k≤123) (ts:List (RawFamily.Token (k+1))):
    Fields.bits (FlattenedInput.encode (fun s=>(alphabet (show k+1≤124 by omega)).put (some s)) ts)=ts.flatMap (token hk):=by
  unfold Fields.bits FlattenedInput.encode;rw [List.ofFn_mul]
  have point (i:Fin ts.length) (h:Fin 7):
      (let j:Fin ts.length×Fin 7:=finProdFinEquiv.symm ⟨i.val*7+h.val,by omega⟩;(alphabet (show k+1≤124 by omega)).put (some (ts.get j.1)) j.2)=
        (alphabet (show k+1≤124 by omega)).put (some (ts.get i)) h:=by
    have eq:(⟨i.val*7+h.val,by omega⟩:Fin (ts.length*7))=finProdFinEquiv (i,h):=by apply Fin.ext;simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq,Equiv.symm_apply_apply]
  simp only [point];change (List.ofFn (fun i=>token hk (ts.get i))).flatten=_
  rw [List.ofFn_comp' ts.get (token hk),List.ofFn_get];exact List.flatMap_def.symm

theorem query_frame {α:Type u} (src:α→Word) (hk:k≤123) (val:α→Fin k→ℕ) (payload:α→Word)
    (args:∀i,Prints src (fun x=>tally (val x i))) (data:Prints src payload):
    Prints src (fun x=>Fields.bits (binarySource hk (val x) (payload x))):=by
  let enc:=token hk
  have one (j:Fin k):Prints src (fun x=>(List.replicate (val x j) (.parameter j.castSucc:RawFamily.Token (k+1))).flatMap enc):=by
    apply ((args j).then_ (substitute _ (fun _=>enc (.parameter j.castSucc)))).congr
    intro x;simpa only [NativeDfsControl.Files.tally,List.length_replicate] using
      GlobalParityParameterFrame.replicated (tally (val x j)) (.parameter j.castSucc) enc
  have pre (n:ℕ) (h:n≤k):Prints src (fun x=>(RawFamily.header (extend (val x) 0) n (by omega)).flatMap enc):=by
    induction n with
    | zero=>exact constant src []
    | succ n ih=>
      let j:Fin k:=⟨n,h⟩
      apply ((ih (by omega)).append (one j)).congr
      intro x;rw [RawFamily.header,List.flatMap_append]
      have eq:extend (val x) 0 (⟨n,by omega⟩:Fin (k+1))=val x j:=by
        change extend (val x) 0 j.castSucc=_;rw [extend,Fin.lastCases_castSucc]
      rw [eq];rfl
  have marker:=constant src (enc (.parameter (Fin.last k)))
  have bits:=data.then_ (substitute payload (fun b=>enc (.payload b)))
  have stop:=constant src (enc .end_)
  apply ((pre k le_rfl).append (marker.append (bits.append stop))).congr
  intro x;rw [binarySource,token_stream hk];simp only [sourceFile,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc,enc]
#print axioms query_frame
end Paper7.GlobalParityMoment
end
