import Paper7.GlobalParityCompleteHost
import Paper7.GlobalParityBareSigns

/-! One bare physical permission word determines its own padded vertex
count, original verifier width and copy multiplicity. The output is the
ordinary numbered CNF of every gate, pin and incidence of that host. -/
noncomputable section
namespace Paper7.GlobalParitySignedBinary
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation DNNF.Explicit.PinnedFile
open GlobalParityBareSigns GlobalParitySignDimensions GlobalParityCompleteHost PermanentEncoding OrdinaryPermissions
open HCSwitch (loopless)
def dims:Term 3:=(index (k:=1)).up
def length3:Term 3:=lengthTerm.up.up
def copies3:Term 3:=index.times index
def script4:ReadPlan 4:=script dims.up index copies3.up ((length3.up).plus (.constant 1)) length3.up
def plan:ReadPlan 3:=GlobalParityDimensionPlan.measure dims script4
theorem fields_ (d:ℕ):dims.eval (env d)=d ∧ length3.eval (env d)=length_ d ∧ copies3.eval (env d)=copies d:=by
  simp only [dims,length3,copies3,env,Term.lifted,index_value,Term.times_value,GlobalParitySignDimensions.copies,pow_two];simp [lengthTerm];rfl
theorem inner (D w K z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (d t c:ℕ) (s:Pin (Edge (loopless (d+1))) c→Bool)
    (dim:D.eval v=d+1) (w_:w.eval v=t) (k_:K.eval v=c)
    (sign:∀i,m (GlobalParityPermissionOffsets.offset i)=s i) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (script D w K z o).bits v m=PermissionIndexedFile.write (form d t c s):=by
  subst t;subst c;exact written D w K z o v m d s dim sign lo hi
theorem actual (d:ℕ) (x:Input) (len:x.1=length_ (d+1)) (s:Pin (Edge (loopless (d+1))) (copies (d+1))→Bool)
    (sign:∀i,ram x (GlobalParityPermissionOffsets.offset i)=s i):
    Raw.original (source plan) x=PermissionIndexedFile.write (form d (Nat.clog 2 (d+1)) (copies (d+1)) s):=by
  let v:=env (d+1);let u:=extend v (Nat.clog 2 (d+1))
  obtain ⟨dm,ln,cp⟩:=fields_ (d+1)
  have positive:0 < dims.eval (env (d+1)):=by rw [dm];omega
  rw [read _ _ len,plan,GlobalParityDimensionPlan.measured dims _ _ _ positive,dm]
  apply inner dims.up index copies3.up (length3.up.plus (.constant 1)) length3.up u (ram x) d _ _ s
    ((Term.lifted ..).trans dm) (index_value ..) ((Term.lifted ..).trans cp) sign
  · change ram x (length3.up.eval u+1:ℕ)=false;rw [Term.lifted,ln,←len];exact (cells x).2.1
  · rw [Term.lifted,ln,←len];exact (cells x).1
theorem ordinary:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin M o f (fun n=>C*(n+1)^e) ∧
    ∀d:ℕ,∀x:Input, x.1=length_ (d+1)→∀s:Pin (Edge (loopless (d+1))) (copies (d+1))→Bool,
      (∀i,ram x (GlobalParityPermissionOffsets.offset i)=s i)→
      f x=Fields.word (PermissionIndexedFile.write (form d (Nat.clog 2 (d+1)) (copies (d+1)) s)):=by
  let T:=source plan
  obtain ⟨C,e,h⟩:=Raw.files T
  exact ⟨Raw.machine T,Raw.port T,fun x=>Fields.word (Raw.original T x),C,e,h,fun d x bound s ok=>congrArg Fields.word (actual d x bound s ok)⟩
#print axioms ordinary
end Paper7.GlobalParitySignedBinary
end
