import Paper7.NativeDfsNamedBundle
import Paper7.NativeDfsRawParameterFields
import Paper7.NativeFamilyGuardTemplate
/-! Split the one complete Taylor output into successive nominal
coordinate blocks, stamp each with its measured derivative number,
and emit the self-delimiting original Hermite records in order. -/
namespace Paper7.NativeDfsActive.Rows
open NativeDfsControl.Files NativeDfsNetwork.Directory.File.Named NativePhysicalSlots.Stream
open NativeBinary NativeGraphFrame PermissionCoordinateInput NativeMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def width:Term 11:=(Term.var 6).times (.var 10)
def total:Term 11:=width.times (.var 9)
def limit:Term 11:=((NativeFamilyGuard.parameters 11).plus width).plus (.constant 1)
def arg (i:Fin 11):Term 12:=if i=8 then index else (Term.var i).up
def record:Plan 12:=
  NativeGraphFrame.frame (by decide:11≤252) (fun i=>unary (by decide:11≤252) i (arg i))
    (interval (width.up.times index) width.up)
def emit_:Plan 11:=times (.var 9) (paired record skip_)
def args (v:Fin 11→ℕ) (j:ℕ):Fin 11→ℕ:=fun i=>if i=8 then j else v i
def size_ (v:Fin 11→ℕ):ℕ:=v 6*v 10
def contents (v:Fin 11→ℕ) (x:ℕ→ℕ→FinitePrecision.Word (v 10)):List Bool:=blocks (v 9) (fun j=>words (v 10) (v 6) (x j))
def body (v:Fin 11→ℕ) (x:ℕ→ℕ→FinitePrecision.Word (v 10)) (j:ℕ):List Bool:=
  Fields.bits (RawFamily.binarySource (by decide:11≤252) (args v j) (words (v 10) (v 6) (x j)))
def records (v:Fin 11→ℕ) (x:ℕ→ℕ→FinitePrecision.Word (v 10)):List Bool:=blocks (v 9) (fun j=>pair (body v x j) [])

theorem printed (v:Fin 11→ℕ) (x:ℕ→ℕ→FinitePrecision.Word (v 10)):
    text_ (limit.eval v) (memory (contents v x)) (total.eval v) emit_ v=records v x:=by
  let m:=memory (contents v x);let W:=size_ v;let N:=v 9;let U:=limit.eval v;let C:=total.eval v
  have sz:width.eval v=W:=Term.times_value ..
  have cap:C=W*N:=by change total.eval v=_;rw [total,Term.times_value,sz];rfl
  have lim:U=(NativeFamilyGuard.parameters 11).eval v+W+1:=by change limit.eval v=_;unfold limit;change _+width.eval v+1=_;rw [sz]
  have within (i:Fin 11):v i<U:=by have:=NativeFamilyGuard.parameters_bound v i;omega
  change text_ U m C emit_ v=_
  rw [emit_,repeat_ _ _ _ _ _ _ (Nat.le_of_lt (within 9)),records,blocks]
  apply List.flatMap_congr;intro j hj
  have valid:j<N:=List.mem_range.mp hj
  let z:=extend v j
  have nums (i:Fin 11):(arg i).eval z=args v j i:=by
    by_cases hi:i=8
    · rw [arg,args,if_pos hi,if_pos hi];exact index_value ..
    · rw [arg,args,if_neg hi,if_neg hi];exact Term.lifted ..
  have argsBound (i:Fin 11):(arg i).eval z≤U:=by
    rw [nums]
    by_cases h:i=8
    · rw [args,if_pos h];exact (valid.trans (within 9)).le
    · rw [args,if_neg h];exact (within i).le
  have hlen (i:ℕ):(words (v 10) (v 6) (x i)).length=W:=bytes ..
  have loc: (width.up.times index).eval z=W*j:=by rw [Term.times_value,Term.lifted,sz,index_value]
  have w_:width.up.eval z=W:=(Term.lifted ..).trans sz
  have window:W*j+W≤C:=by rw [cap,←Nat.mul_succ];exact Nat.mul_le_mul_left _ valid
  have bits:=blocks_field W N 0 j _ hlen m valid (memory_view (contents v x))
  rw [Nat.zero_add] at bits
  have copy_:=interval_ (width.up.times index) width.up U z m C (by rw [w_];omega) (by rw [loc,w_];exact window)
  rw [loc,w_] at copy_
  rw [makes_pair,skipped,record,framed _ _ _ _ _ _ _ argsBound,copy_,bits]
  exact congrArg (fun ns=>pair (Fields.bits (RawFamily.binarySource (by decide:11≤252) ns (words (v 10) (v 6) (x j)))) []) (funext nums)

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀v (x:ℕ→ℕ→FinitePrecision.Word (v 10)),Fields.bits (F (RawFamily.binarySource (by decide:11≤252) v (contents v x)))=records v x:=by
  obtain ⟨D,o,F,A,e,clk,out⟩:=physical (by decide:11≤252) (.empty:Family 11) emit_ limit total
  exact ⟨D,o,F,A,e,clk,fun v x=>(out v _ (show 0<limit.eval v from Nat.zero_lt_succ _)).trans (printed v x)⟩
end Paper7.NativeDfsActive.Rows
#print axioms Paper7.NativeDfsActive.Rows.ordinary
