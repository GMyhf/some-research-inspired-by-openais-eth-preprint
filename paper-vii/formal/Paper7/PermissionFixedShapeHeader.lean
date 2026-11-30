import Paper7.PermissionFixedShapePrinter
import Paper7.DNNFExplicitPinnedSource
import Paper7.NativePhysicalPublicTokens

/-! Generate both public size tracks from the length of a single source
word. The second seven-track parameter counts the actual dyadic scales. -/
namespace Paper7.PermissionFixedShapeHeader
open WordSimulation WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation NativeBoolean.ParameterStream
open DNNF.Explicit.PinnedFile
abbrev Tok:=RawFamily.Token 3
def bytes (a:Tok):List Bool:=List.ofFn ((alphabet (by decide:3≤124)).put (some a))
def literal (z o:Term k):List Bool→ReadPlan k
  | []=>.none_ | b::xs=>.append_ (.cell (if b then o else z)) (literal z o xs)
theorem typed (z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true) (xs:List Bool):
    (literal z o xs).bits v m=xs:=by
  induction xs with
  | nil=>rfl
  | cons b xs h=>
    simp only [literal,append_bits,cell_bit,h];cases b <;> simp [lo,hi]
theorem token_bytes (ts:List Tok):
    Fields.bits (FlattenedInput.encode (fun s=>(alphabet (by decide:3≤124)).put (some s)) ts)=ts.flatMap bytes:=by
  unfold Fields.bits FlattenedInput.encode
  rw [List.ofFn_mul]
  have point (i:Fin ts.length) (h:Fin 7):
      (let j:Fin ts.length×Fin 7:=finProdFinEquiv.symm ⟨i.val*7+h.val,by omega⟩;(alphabet (by decide:3≤124)).put (some (ts.get j.1)) j.2)=
        (alphabet (by decide:3≤124)).put (some (ts.get i)) h:=by
    have eq:(⟨i.val*7+h.val,by omega⟩:Fin (ts.length*7))=finProdFinEquiv (i,h):=by apply Fin.ext;simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq,Equiv.symm_apply_apply]
  simp only [point]
  change (List.ofFn (fun i=>bytes (ts.get i))).flatten=_
  rw [List.ofFn_comp' ts.get bytes,List.ofFn_get];exact List.flatMap_def.symm
def size (s:Term k):=((Term.constant 2).plus s).plus (s.times s)
def plan (s z o:Term k):ReadPlan k:=.append_ (.each_ s (literal z.up o.up (bytes (.parameter 0))))
  (.append_ (.dyadic false (size s) (literal z.up o.up (bytes (.parameter 1))))
      (literal z o (bytes (.parameter 2)++bytes .end_)))
theorem source_ (s:ℕ):sourceFile (PermissionFixedShapeCircuit.v s) []=
    List.replicate s (.parameter 0)++List.replicate (UniversalCodec.width s) (.parameter 1)++[.parameter 2,.end_]:=by
  simp only [sourceFile,RawFamily.header,List.nil_append,List.map_nil,List.append_nil,List.append_assoc]
  rfl
theorem planned (s z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (plan s z o).bits v m=Fields.bits (PermissionFixedShapePrinter.source (s.eval v)):=by
  let S:=s.eval v;let n:=(size s).eval v
  have sz:n=2+S+S^2:=by dsimp [n,size,S,Term.plus,Term.eval,Bin.eval];rw [Term.times_value,pow_two]
  let b:=UniversalCodec.width S
  have dy:(dyads n).length=b:=by rw [scales n (by omega),List.length_map,List.length_range];change Nat.clog 2 n=Nat.clog 2 _;rw [sz]
  have each_ (t:Tok) (j:ℕ):(literal z.up o.up (bytes t)).bits (extend v j) m=bytes t:=
    typed _ _ _ m (by rwa [Term.lifted]) (by rwa [Term.lifted]) _
  change _=Fields.bits (FlattenedInput.encode _ (sourceFile (PermissionFixedShapeCircuit.v S) []))
  rw [token_bytes,source_]
  simp only [plan,append_bits]
  rw [each_bits,typed z o v m lo hi]
  have loop:(ReadPlan.dyadic false (size s) (literal z.up o.up (bytes (.parameter 1)))).bits v m=
      (dyads n).flatMap (fun j=>(literal z.up o.up (bytes (.parameter 1))).bits (extend v j) m):=by
    change List.map _ (List.flatMap _ _) = _;rw [List.map_flatMap];rfl
  rw [loop];simp only [each_]
  rw [NativePhysicalSlots.File.replicated (List.range (s.eval v)) (.parameter 0) bytes,
    NativePhysicalSlots.File.replicated (dyads n) (.parameter 1) bytes,dy,List.length_range]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl
def gen:Source 1:=combine (only (Static.constant lengthTerm true)) (plan lengthTerm (lengthTerm.plus (.constant 1)) lengthTerm).asSource
theorem actual (x:Input):Raw.original gen x=Fields.bits (PermissionFixedShapePrinter.source x.1):=by
  let s:=x.1;let v:Fin 1→ℕ:=fun _=>s;let m:=Streaming.sym false (Fields.bits x);let M:=writeRow 0 m (constantRow s true)
  have seed:result ((only (Static.constant lengthTerm true)).chunks v) m=(M,[]):=rfl
  have hi:M (s:ℕ)=true:=(last_write m _).trans (read_constant ..)
  have lo:M (s+1:ℕ)=false:=by
    have old (i:ℕ) (off:i≠s):M i=m i:=other_write m _ i off
    have at_ (i:ℕ):m i=TrackLoad.valbit x i:=(TrackLoad.list_value x i).symm
    rw [old _ (by omega),at_]
    unfold TrackLoad.valbit;exact dif_neg (by rintro ⟨_,bound⟩;change s+1<s at bound;omega)
  let a:=plan lengthTerm (lengthTerm.plus (.constant 1)) lengthTerm
  have vals:=planned lengthTerm (lengthTerm.plus (.constant 1)) lengthTerm v M lo hi
  have exact_:=ReadPlan.read_all a v M
  change result (a.asSource.chunks v) M=(M,a.bits v M) at exact_;rw [show a.bits v M=_ from vals] at exact_
  change (result ((only (Static.constant lengthTerm true)).chunks v++a.asSource.chunks v) m).2=_
  rw [joined,seed];exact congrArg Prod.snd exact_
#print axioms planned
#print axioms actual
end Paper7.PermissionFixedShapeHeader

