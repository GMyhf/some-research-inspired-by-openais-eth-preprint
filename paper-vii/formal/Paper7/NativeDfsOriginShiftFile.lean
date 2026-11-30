import Paper7.NativeDfsOriginWord
import Paper7.NativePhysicalStreamFile
import Paper7.NativePhysicalStreamSource
import Paper7.NativePhysicalStreamBytes
import Paper7.AlgebraPermissionCoordinateInput

/-! After all rows have been accumulated, read the genuine upper
slice of each complete word exactly once. All coordinates, including
zero outputs and the empty array, are physically printed. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.ShiftFile
open NativeBinary FinitePrecision PermissionCoordinateInput NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def params (B p C:ℕ):Fin 3→ℕ:=![B,p,C]
def widthT:Term 3:=(Term.var 0).plus (.var 1)
def room:Term 3:=widthT.times (.var 2)
def limit:Term 3:=(widthT.plus (.var 2)).plus (.constant 1)
def offsetT:Term 4:=(widthT.up.times index).plus (Term.var (k:=3) 0).up
def script:Plan 3:=times (.var 2) (interval offsetT (Term.var (k:=3) 1).up)

theorem emitted (B p C:ℕ) (xs:ℕ→Word (B+p)):
    let v:=params B p C
    text_ (limit.eval v) (memory (words (B+p) C xs)) (room.eval v) script v=
      words p C (fun i=>publicShift p B (xs i)):=by
  let v:=params B p C
  let m:=memory (words (B+p) C xs)
  let U:=limit.eval v
  let cap:=room.eval v
  have read_:cap=(B+p)*C:=by
    change (widthT.times (.var 2)).eval v=_
    rw [Term.times_value]
    rfl
  have budget:U=B+p+C+1:=rfl
  change text_ U m cap (times _ _) v=_
  rw [repeat_ _ _ _ _ _ _ (by change C≤U;omega)]
  change (List.range C).flatMap _=(List.range C).flatMap _
  apply List.flatMap_congr
  intro j hj
  have fit:j<C:=List.mem_range.mp hj
  let ns:=extend v j
  have at_:offsetT.eval ns=(B+p)*j+B:=by
    change (widthT.up.times index).eval ns+(Term.var (k:=3) 0).up.eval ns=_
    rw [Term.times_value,Term.lifted,Term.lifted,index_value]
    rfl
  have len:(Term.var (k:=3) 1).up.eval ns=p:=by rw [Term.lifted];rfl
  have raw:view m ((B+p)*j) (B+p)=encode _ (xs j):=by
    simpa only [Nat.zero_add] using field (B+p) C 0 j xs m fit (memory_view _)
  have value:=WordRows.upper_slice m ((B+p)*j) p B (xs j) raw
  rw [interval_ _ _ _ _ _ _ (by rw [len];omega) (by
    rw [at_,len,read_]
    have bound:=Nat.mul_le_mul_left (B+p) fit
    rw [Nat.mul_succ] at bound
    omega),at_,len]
  exact value

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃K e:ℕ,
    PrintsWithin D o F (fun n=>K*(n+1)^e) ∧ ∀B p C,∀xs:ℕ→Word (B+p),
    Fields.bits (F (RawFamily.binarySource (by decide:3≤252) (params B p C) (words (B+p) C xs)))=
      words p C (fun i=>publicShift p B (xs i)):=by
  obtain ⟨D,o,F,K,e,time,write⟩:=physical (by decide:3≤252) (.empty:Family 3) script limit room
  refine ⟨D,o,F,K,e,time,?_⟩
  intro B p C xs
  exact (write (params B p C) (words (B+p) C xs) (Nat.zero_lt_succ _)).trans (emitted B p C xs)

end Paper7.NativeDfsOrigin.ShiftFile
#print axioms Paper7.NativeDfsOrigin.ShiftFile.ordinary
