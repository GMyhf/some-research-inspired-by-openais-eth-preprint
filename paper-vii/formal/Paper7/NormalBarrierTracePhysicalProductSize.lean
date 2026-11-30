import Paper7.NormalBarrierTracePhysicalWordSize
import Paper7.NativePublicBinaryFiles
import Paper7.QuadraticVerifierPhysicalPolicyDigits
import Paper7.CircuitBlocksDeployedReversal
import Paper7.NativeBinaryMultiplyTemplate

/-! Input fields can contain an exponentially large integer as a short
coefficient word. Its product and significant length are obtained with
actual bounded-width bit operations. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy

theorem numeric {α:Type} (s:α→Word) (w n:α→ℕ) (bound:∀x,n x<2^w x)
    (size_:Prints s (fun x=>tally (w x))) (unary:Prints s (fun x=>tally (n x))):
    Prints s (fun x=>mask (w x) (n x)):=by
  let msb:=fun x=>CircuitEncoding.Code.field (w x) (n x)
  have given:=NativePublicNumbers.binary_from s w n bound size_ unary
  apply (given.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex msb)).congr;intro x
  change (CircuitEncoding.Code.field (w x) (n x)).reverse=_
  rw [←binary_field _ _ (bound x),List.reverse_reverse];rfl

def W:Term 1:=.var 0
def D:Term 1:=W.plus W
def dest:Term 1:=accTerm D W W
def bank:Term 1:=dest.plus W
def product:Family 1:=mulTemplate W W (.constant 0) W D bank

theorem multiply {α:Type} (s:α→Word) (w a b:α→ℕ) (fit:∀x,b x<2^w x)
    (left:Prints s (fun x=>mask (w x) (a x))) (right:Prints s (fun x=>mask (w x) (b x))):
    Prints s (fun x=>mask (w x) (a x*b x)):=by
  let V:=fun (x:α) (_:Fin 1)=>w x
  let payload:=fun x=>mask (w x) (a x)++mask (w x) (b x)
  have len:=left.length_.congr (fun x=>congrArg tally (size (w x) (a x)))
  have req:=Files.frame s (by decide:1≤252) V payload (fun _=>len) (left.append right)
  obtain ⟨M,o,f,A,e,clock,prints⟩:=PermissionExposedSliceFile.ordinary product (by decide:1≤252) dest W
  apply req.raw clock;intro x
  let I:=w x;let m:=memory (payload x);let xs:=mask I (a x);let ys:=mask I (b x)
  obtain ⟨lo,hi⟩:=view_split m 0 xs ys (memory_view (payload x))
  have hx:xs.length=I:=size ..;have hy:ys.length=I:=size ..
  rw [hx] at lo;rw [hx,hy,Nat.zero_add] at hi
  apply (prints (V x) (payload x)).trans
  change view (rows 0 m ((mulTemplate W W (.constant 0) W D bank).rows (V x))) (dest.eval (V x)) I=_
  rw [mul_template,show dest.eval (V x)=acc (I+I) I I from acc_term ..]
  exact mul_value I I 0 I (I+I) (bank.eval (V x)) (a x) (b x) m
    (by omega) le_rfl (by change acc (I+I) I I+I≤dest.eval (V x)+I;unfold dest;rw [acc_term];exact le_rfl) (fit x) lo hi

theorem all_ones (r z:ℕ):mask (r+z) (2^r-1)=tally r++List.replicate z false:=by
  rw [NativeDfsLeaf.MaskFile.mask,low_digits]
  apply List.ext_getElem
  · simp [tally]
  · intro i hi hj
    rw [List.getElem_ofFn,Nat.testBit_two_pow_sub_one]
    by_cases le:i<r
    · rw [List.getElem_append_left (by simpa [tally] using le)];simp [le,tally]
    · rw [List.getElem_append_right (by simp only [tally,List.length_replicate];omega)]
      simp [le]

end Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize.multiply
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize.all_ones

