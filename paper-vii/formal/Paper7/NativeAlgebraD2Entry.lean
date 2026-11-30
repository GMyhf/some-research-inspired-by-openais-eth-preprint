import Paper7.NativeAlgebraD2Post

/-! One genuine local coefficient call is followed by signed array
extension and integer Horner evaluation. Only those printed coefficient
bits, the original vertex and port request, and the original public source
are used. The local call is charged once. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeMonicHorner
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeComplexity.IntegerWeightCode
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Job where
  p:Problem
  i:Fin p.x.count
  bits:Files.Word

def Job.coeff (j:Job):ℕ→ℤ:=coefficientAt (j.p.coeffs j.i j.bits)
def Job.request (j:Job):Files.Word:=pair j.p.x.source
  (pair (CircuitEncoding.Code.field (NativeDfsNetwork.Directory.Creation.originWidth j.p.x.count j.p.x.g.E) j.i.val) j.bits)
def Job.response (j:Job):Files.Word:=pair (tally (j.p.x.bounds j.i+1))
  (dataFile (j.p.x.bounds j.i+2) (j.p.x.n+1) j.coeff)
def Job.resumed (j:Job):Files.Word:=pair j.response j.request
def Job.answer (j:Job):Files.Word:=
  NativeBivariateEvaluate.resultFile j.p.x.localBits (j.p.localValue j.i j.bits)

theorem widened_coefficients:Prints Job.resumed
    (fun j=>dataFile (j.p.x.localBits+1) (j.p.x.n+1) j.coeff):=by
  have original:Prints Job.resumed (fun j=>j.p.x.source):=(copy Job.resumed).second.first
  have localheight:Prints Job.resumed (fun j=>tally (j.p.x.bounds j.i+1)):=(copy Job.resumed).first.first
  have input:Prints Job.resumed (fun j=>dataFile ((j.p.x.bounds j.i+1)+1) (j.p.x.n+1) j.coeff):=
    (copy Job.resumed).first.second
  have width:Prints Job.resumed (fun j=>tally (j.p.x.localBits+1)):=
    (original.then_ (dimensions.2.2.2.2.1.reindex (fun j:Job=>j.p.x))).successor
  have count:Prints Job.resumed (fun j=>tally (j.p.x.n+1)):=
    (original.then_ ((parameter 3).reindex (fun j:Job=>j.p.x))).successor
  apply NativeSignedArray.resize Job.resumed (fun j=>j.p.x.bounds j.i+1)
    (fun j=>j.p.x.localBits+1) (fun j=>j.p.x.n+1) Job.coeff _ localheight width count input
  intro j a ha
  change (coefficientAt (j.p.coeffs j.i j.bits) a).natAbs<2^(j.p.x.bounds j.i+1)
  rw [coefficientAt,dif_pos ha]
  have h:=j.p.height j.i j.bits ⟨a,ha⟩
  change (j.p.coeffs j.i j.bits ⟨a,ha⟩).natAbs≤2^(j.p.x.bounds j.i) at h
  have pos:=Nat.two_pow_pos (j.p.x.bounds j.i)
  rw [pow_succ];omega

theorem single_value (j:Job):NativeBivariateEvaluate.value (j.p.x.radix+1) 1 (j.p.x.n+1) 1
    (fun _=>j.coeff)=j.p.localValue j.i j.bits:=by
  change evalDigits _ [evalDigits _ ((List.range (j.p.x.n+1)).map j.coeff)]=_
  simp only [evalDigits,mul_zero,add_zero]
  simpa only [Job.coeff,Nat.cast_pow,Nat.cast_ofNat] using
    entry_value (j.p.coeffs j.i j.bits) ((2:ℤ)^(j.p.x.radix+1))

theorem after_coefficients:Prints Job.resumed Job.answer:=by
  have old:Prints Job.resumed (fun j=>j.p.x.source):=(copy Job.resumed).second.first
  let v:=fun j:Job=>NativeBivariateEvaluate.params (j.p.x.radix+1) 1 (j.p.x.n+1) 1 j.p.x.localBits
  have params (i:Fin 5):Prints Job.resumed (fun j=>tally (v j i)):=by
    fin_cases i
    · exact (old.then_ (dimensions.1.reindex (fun j:Job=>j.p.x))).successor
    · exact constant _ (tally 1)
    · exact (old.then_ ((parameter 3).reindex (fun j:Job=>j.p.x))).successor
    · exact constant _ (tally 1)
    · exact old.then_ (dimensions.2.2.2.2.1.reindex (fun j:Job=>j.p.x))
  have raw:Prints Job.resumed (fun j=>NativeBivariateEvaluate.rawFile j.p.x.localBits
      (j.p.x.n+1) 1 (fun _=>j.coeff)):=by
    apply widened_coefficients.congr
    intro j
    simp only [NativeBivariateEvaluate.rawFile,dataFile,Nat.mul_one,NativeMoment.blocks]
    apply List.flatMap_congr
    intro a ha
    rw [Nat.mod_eq_of_lt (List.mem_range.mp ha)]
  have prep:=frame Job.resumed (by decide:5≤252) v _ params raw
  obtain ⟨D,o,f,A,e,clk,out⟩:=NativeBivariateEvaluate.ordinary
  apply prep.raw clk
  intro j
  have h:=out (j.p.x.radix+1) 1 (j.p.x.n+1) 1 j.p.x.localBits (fun _=>j.coeff)
    (by rw [single_value];exact local_small j.p j.i j.bits)
  rw [single_value] at h
  exact h

theorem local_evaluator (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀(j:Job) (t W:ℕ),
      FileCall.Returns D o (Fields.word j.request) (Fields.word j.response) t W→
      let P:=A*(j.request.length+j.response.length+1)^e
      ∃u≤P+t,FileCall.Returns Z z (Fields.word j.request) (Fields.word j.answer) u (P+W):=
  callback (copy Job.request) after_coefficients D o

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.after_coefficients
#print axioms Paper7.NativeAlgebraD2.local_evaluator
