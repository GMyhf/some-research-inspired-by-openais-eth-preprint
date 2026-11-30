import Paper7.NativePhysicalPublicTokens
import Paper7.RawFamilyBinarySource

/-! Uniformly construct every byte of a bare family argument file,
including all finite unary field tokens, every payload zero, and
the final delimiter. -/
noncomputable section
namespace Paper7.NativeGraphFrame
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages ReductionLanguages
def bytes (hk:k≤252) (t:RawFamily.Token k):List Bool:=List.ofFn ((RawFamily.alphabet hk).put (some t))
def atom (hk:k≤252) (t:RawFamily.Token k):Plan d:=literal (bytes hk t)
def unary (hk:k≤252) (i:Fin k) (n:Term d):Plan d:=times n (atom hk (.parameter i))
def header (fields:Fin k→Plan d):(n:ℕ)→n≤k→Plan d
  | 0,_=>skip_
  | n+1,h=>.seq (header fields n (by omega)) (fields ⟨n,h⟩)
def frame (hk:k≤252) (fields:Fin k→Plan d) (payload:Plan d):Plan d:=
  .seq (header fields k le_rfl) (.seq (expand (fun b=>bytes hk (.payload b)) payload) (atom hk .end_))

theorem exact_bytes (hk:k≤252) (ts:List (RawFamily.Token k)):
    Fields.bits (FlattenedInput.encode (fun s=>(RawFamily.alphabet hk).put (some s)) ts)=ts.flatMap (bytes hk):=by
  unfold Fields.bits FlattenedInput.encode
  rw [List.ofFn_mul]
  have bit (i:Fin ts.length) (h:Fin 8):
      (let j:Fin ts.length×Fin 8:=finProdFinEquiv.symm ⟨i.val*8+h.val,by omega⟩;(RawFamily.alphabet hk).put (some (ts.get j.1)) j.2)=
        (RawFamily.alphabet hk).put (some (ts.get i)) h:=by
    have eq:(⟨i.val*8+h.val,by omega⟩:Fin (ts.length*8))=finProdFinEquiv (i,h):=by apply Fin.ext;simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq,Equiv.symm_apply_apply]
  simp only [bit]
  change (List.ofFn (fun i=>bytes hk (ts.get i))).flatten=_
  rw [List.ofFn_comp' ts.get (bytes hk),List.ofFn_get];exact List.flatMap_def.symm

theorem unary_ (hk:k≤252) (i:Fin k) (n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C U:ℕ) (hp:n.eval v≤U):
    text_ U m C (unary hk i n) v=(List.replicate (n.eval v) (.parameter i:RawFamily.Token k)).flatMap (bytes hk):=by
  rw [unary,repeat_ _ _ _ _ _ _ hp];simp only [atom,literal_]
  simpa only [List.length_range] using NativePhysicalSlots.File.replicated (List.range (n.eval v)) (.parameter i) (bytes hk)

theorem header_ (hk:k≤252) (fields:Fin k→Plan d) (dims:Fin k→ℕ) (v:Fin d→ℕ) (m:ℤ→Bool) (C U:ℕ)
    (all_:∀i,text_ U m C (fields i) v=(List.replicate (dims i) (.parameter i)).flatMap (bytes hk)) (n:ℕ) (h:n≤k):
    text_ U m C (header fields n h) v=(RawFamily.header dims n h).flatMap (bytes hk):=by
  induction n with
  | zero=>exact skipped ..
  | succ n ih=>rw [header,text_,RawFamily.header,List.flatMap_append,ih (by omega),all_]

theorem framed (hk:k≤252) (fields:Fin k→Term d) (p:Plan d) (v:Fin d→ℕ) (m:ℤ→Bool) (C U:ℕ)
    (small:∀i,(fields i).eval v≤U):
    text_ U m C (frame hk (fun i=>unary hk i (fields i)) p) v=
      Fields.bits (RawFamily.binarySource hk (fun i=>(fields i).eval v) (text_ U m C p v)):=by
  rw [RawFamily.binarySource,exact_bytes,frame]
  simp only [text_,header_ hk _ _ _ _ _ _ (fun i=>unary_ hk i _ _ _ _ _ (small i)),expanded,atom,literal_,
    RawFamily.file,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc]

end Paper7.NativeGraphFrame
#print axioms Paper7.NativeGraphFrame.framed
