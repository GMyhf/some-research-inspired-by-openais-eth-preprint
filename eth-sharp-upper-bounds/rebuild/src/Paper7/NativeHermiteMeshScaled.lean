import Paper7.NativeHermiteMeshShift
import Paper7.NativeHermiteMeshFile

/-! Serialize the numerator and the period-scaled denominator of the
actual origin row. High-precision node values stay in binary throughout. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open HermiteEmitter NativePhysicalSlots.Stream NativeBinary FinitePrecision Coefficients
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def shiftT:Term 6:=((Term.var 5).plus (.constant 1)).times (.var 4)
def scaledWords:Plan 6:=.seq (.seq (interval answer precision) (many shiftT false)) (interval (answer.plus precision) precision)
def printLimit:Term 6:=width.plus (shiftT.plus (.constant 1))
def readLimit:Term 6:=answer.plus width

theorem scaled_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
    ∀Q H b,∀(x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (j:Fin (n i.val)),(∀t<Q,n t≤H)→(∀t<Q,|x t|≤(2:ℤ)^b)→
    let W:=outputWidth Q H b*n i.val;let k:=(b+1)*j.val;let pair:=emit (atFin Q x) (atFin Q n) i j.val
    Fields.bits (f (source Q H b x n i.val j.val))=
      encode W (pair.1:Word W)++encode (W+k) ((pair.2*2^k:ℤ):Word (W+k)):=by
  obtain ⟨D,o,f,A,e,clock,writes⟩:=physical (by decide:6≤252) machine scaledWords printLimit readLimit
  refine ⟨D,o,f,A,e,clock,?_⟩;intro Q H b x n i j fit bounded W k pair
  let v:=args Q H i.val (n i.val) j.val b;let xs:=words W Q H x n
  let m:=rows 0 (memory xs) (machine.rows v);let C:=readLimit.eval v;let U:=printLimit.eval v
  let a:=answer.eval v
  have w:precision.eval v=W:=precision_value ..
  have s:shiftT.eval v=k:=by rw [shiftT,Term.times_value];rfl
  have dd:width.eval v=W+W:=by change precision.eval v+precision.eval v=_;rw [w]
  have lim:U=W+W+(k+1):=by change width.eval v+(shiftT.eval v+1)=_;rw [s,dd]
  have cap:C=a+(W+W):=by change a+width.eval v=_;rw [dd]
  have orig:=output Q H b x n i j fit bounded
  change view m a (width.eval v)=encode W (pair.1:Word W)++encode W (pair.2:Word W) at orig
  have data:view m a ((encode W (pair.1:Word W)++encode W (pair.2:Word W)).length)=encode W (pair.1:Word W)++encode W (pair.2:Word W):=by
    rw [List.length_append,encode_length,encode_length,←dd];exact orig
  obtain ⟨first_,second_⟩:=view_split m a (encode W (pair.1:Word W)) (encode W (pair.2:Word W)) data
  simp only [encode_length] at first_ second_
  have left_:=interval_ answer precision U v m C (by rw [w];omega) (by rw [w];change a+W≤C;omega)
  have zeros:=many_ shiftT false U m C v (by rw [s];omega)
  have end_: (answer.plus precision).eval v=a+W:=by change a+precision.eval v=_;rw [w]
  have right_:=interval_ (answer.plus precision) precision U v m C (by rw [w];omega) (by rw [end_,w];omega)
  rw [w] at left_;rw [w,end_] at right_;rw [s] at zeros
  have text_:=writes v xs (by omega)
  apply text_.trans
  rw [scaledWords,NativePhysicalSlots.Stream.text_,NativePhysicalSlots.Stream.text_,left_,right_,zeros,first_,second_,List.append_assoc,shifted]
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.scaled_file
