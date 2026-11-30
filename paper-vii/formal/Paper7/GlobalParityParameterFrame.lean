import Paper7.NativePhysicalStreamMap
import Paper7.NativePublicQueryBinarySource

/-! Spell the three measured GB6 dimensions and the full random and
public payload using the actual seven-track parameter token file. -/
noncomputable section
namespace Paper7.GlobalParityParameterFrame
open NativePhysicalSlots NativePhysicalSlots.File NativeBinary NativeBoolean.ParameterStream WordSimulation.MultiTape CounterCode Stmt Emitter Public
open Stream CircuitLanguages ReductionLanguages

def spelling (t:RawFamily.Token 4):List Bool:=List.ofFn ((alphabet (by decide:4≤124)).put (some t))
def token (t:RawFamily.Token 4):Plan k:=literal (spelling t)
def repeated (i:Fin 3) (n:Term k):Plan k:=times n (token (.parameter i.castSucc))
def parameters_ (f:Fin 3→Plan k):(n:ℕ)→(h:n≤3)→Plan k
  | 0,_=>skip_
  | n+1,h=>.seq (parameters_ f n (by omega)) (f ⟨n,h⟩)
def package (f:Fin 3→Plan k) (payload:Plan k):Plan k:=.seq (parameters_ f 3 le_rfl) (.seq (token (.parameter (Fin.last 3)))
  (.seq (expand (fun b=>spelling (.payload b)) payload) (token .end_)))

theorem token_bits (ts:List (RawFamily.Token 4)):
    Fields.bits (FlattenedInput.encode (fun s=>(alphabet (by decide:4≤124)).put (some s)) ts)=ts.flatMap spelling:=by
  unfold Fields.bits FlattenedInput.encode
  rw [List.ofFn_mul]
  have point (i:Fin ts.length) (h:Fin 7):
      (let j:Fin ts.length×Fin 7:=finProdFinEquiv.symm ⟨i.val*7+h.val,by omega⟩;(alphabet (by decide:4≤124)).put (some (ts.get j.1)) j.2)=
        (alphabet (by decide:4≤124)).put (some (ts.get i)) h:=by
    have eq:(⟨i.val*7+h.val,by omega⟩:Fin (ts.length*7))=finProdFinEquiv (i,h):=by apply Fin.ext;simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq,Equiv.symm_apply_apply]
  simp only [point]
  change (List.ofFn (fun i=>spelling (ts.get i))).flatten=_
  rw [List.ofFn_comp' ts.get spelling,List.ofFn_get];exact List.flatMap_def.symm

theorem replicated {S V:Type} (xs:List S) (t:V) (code:V→List Bool):
    xs.flatMap (fun _=>code t)=(List.replicate xs.length t).flatMap code:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.length_cons,List.replicate_succ,List.flatMap_cons,ih]

theorem repeated_ (i:Fin 3) (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (small:n.eval v≤U):
    text_ U m C (repeated i n) v=(List.replicate (n.eval v) (.parameter i.castSucc:RawFamily.Token 4)).flatMap spelling:=by
  rw [repeated,repeat_ _ _ _ _ _ _ small]
  simp only [token,literal_]
  simpa only [List.length_range] using replicated (List.range (n.eval v)) (.parameter i.castSucc) spelling

theorem params_ (f:Fin 3→Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (val:Fin 3→ℕ)
    (rep:∀i,text_ U m C (f i) v=(List.replicate (val i) (.parameter i.castSucc:RawFamily.Token 4)).flatMap spelling)
    (n:ℕ) (h:n≤3):
    text_ U m C (parameters_ f n h) v=(RawFamily.header (extend val 0) n (by omega)).flatMap spelling:=by
  induction n with
  | zero=>exact skipped ..
  | succ n ih=>
    rw [parameters_,text_,RawFamily.header,List.flatMap_append,ih (by omega),rep]
    have val_:(extend val 0) (⟨n,by omega⟩:Fin 4)=val ⟨n,h⟩:=by
      change extend val 0 (⟨n,h⟩:Fin 3).castSucc=_
      simp only [extend,Fin.lastCases_castSucc]
    rw [val_];rfl

theorem packaged (f:Fin 3→Plan k) (P:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (val:Fin 3→ℕ) (pre:List Bool)
    (rep:∀i,text_ U m C (f i) v=(List.replicate (val i) (.parameter i.castSucc:RawFamily.Token 4)).flatMap spelling)
    (data:text_ U m C P v=pre):
    text_ U m C (package f P) v=Fields.bits (binarySource (by decide:3≤123) val pre):=by
  rw [binarySource,token_bits,package]
  simp only [text_,params_ f v m C U val rep,token,literal_,expanded,data,sourceFile,
    List.flatMap_append,List.flatMap_singleton,List.flatMap_map,List.append_assoc]

end Paper7.GlobalParityParameterFrame
#print axioms Paper7.GlobalParityParameterFrame.packaged
