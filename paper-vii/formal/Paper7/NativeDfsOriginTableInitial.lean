import Paper7.NativeDfsOriginTableRow
import Paper7.NativeDfsFileOperations

/-! The parent reads only its original mesh and output dimensions.
Its common precision and entire zero accumulator are generated
locally on the ordinary tape. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision NativeMesh NativeHermiteMachine NativeHermiteMachine.Mesh HermiteEmitter
open NativeDfsControl.Files PermissionCoordinateInput NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

namespace Parent
def maximumT:Term 7:=(Term.var 4).times (.var 3)
def baseWidthT:Term 7:=(Coefficients.radiusT ((Term.var 1).plus (.var 1)) maximumT (.var 2)).plus (.constant 1)
def commonT:Term 7:=
  (((baseWidthT.plus ((Term.var 2).plus (.constant 1))).times maximumT).plus
    (((Term.constant 8).times (.var 4)).times (.var 1))).plus
    ((((Term.constant 8).times (.var 0)).times ((Term.var 2).plus (.constant 1))).plus (.constant 1))
def sizeT:Term 7:=(commonT.plus (.var 5)).times (.var 6)

theorem common_measured (q:Parent):commonT.eval q.params=q.B:=by
  have base:baseWidthT.eval q.params=outputWidth (2^(q.a+1)) (height q.M q.u*q.u) q.a:=by
    change (Coefficients.radiusT _ _ _).eval q.params+1=_
    rw [radiusT_value,maximumT,Term.times_value]
    change heightExponent (2^q.a+2^q.a) (height q.M q.u*q.u) q.a+1+1=_
    have power:2^q.a+2^q.a=2^(q.a+1):=by rw [pow_succ];omega
    rw [power];rfl
  change ((baseWidthT.plus ((Term.var 2).plus (.constant 1))).times maximumT).eval q.params+
    (((Term.constant 8).times (.var 4)).times (.var 1)).eval q.params+
    ((((Term.constant 8).times (.var 0)).times ((Term.var 2).plus (.constant 1))).eval q.params+1)=_
  rw [Term.times_value,Term.times_value,Term.times_value,Term.times_value,Term.times_value]
  change (baseWidthT.eval q.params+(q.a+1))*maximumT.eval q.params+8*height q.M q.u*2^q.a+(8*q.M*(q.a+1)+1)=_
  rw [base,maximumT,Term.times_value]
  change (outputWidth (2^(q.a+1)) (height q.M q.u*q.u) q.a+(q.a+1))*(height q.M q.u*q.u)+
    8*height q.M q.u*2^q.a+(8*q.M*(q.a+1)+1)=_
  dsimp only [Parent.B,rowWidth]
  omega

theorem size_measured (q:Parent):sizeT.eval q.params=(q.B+q.p)*q.C:=by
  rw [sizeT,Term.times_value]
  change (commonT.eval q.params+q.p)*q.C=_
  rw [common_measured]

theorem words_zero (w C:ℕ):words w C (fun _=>0)=List.replicate (w*C) false:=by
  induction C with
  | zero=>rfl
  | succ C ih=>
    have zero:encode w (0:FinitePrecision.Word w)=List.replicate w false:=by
      rw [show (0:FinitePrecision.Word w)=(0:ℕ) by simp,encode_cast,low_zero]
    rw [PermissionCoordinateInput.words,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change words w C (fun _=>0)++encode w (0:FinitePrecision.Word w)=_
    rw [ih,zero,←List.replicate_add,Nat.mul_succ]

theorem initial:Prints source (fun q=>words (q.B+q.p) q.C (fun _=>0)):=by
  obtain ⟨D,o,F,C,d,time,emits⟩:=physical (by decide:7≤252) (.empty:Family 7)
    (many sizeT false) (sizeT.plus (.constant 1)) (.constant 0)
  refine ⟨D,o,F,C,d,time,?_⟩
  intro q
  have out:=emits q.params [] (Nat.zero_lt_succ _)
  have text:=many_ sizeT false (sizeT.eval q.params+1) (memory []) 0 q.params (Nat.le_succ _)
  have exact_:Fields.bits (F (RawFamily.binarySource (by decide:7≤252) q.params []))=
      words (q.B+q.p) q.C (fun _=>0):=by
    apply out.trans
    change text_ (sizeT.eval q.params+1) (memory []) 0 (many sizeT false) q.params=_
    rw [text,size_measured,words_zero]
  change F (Fields.word (Fields.bits (RawFamily.binarySource (by decide:7≤252) q.params [])))=_
  rw [Fields.word_bits]
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word exact_)

end Parent
end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.Parent.initial
