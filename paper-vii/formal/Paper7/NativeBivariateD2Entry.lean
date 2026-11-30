import Paper7.NativeBivariateD2Post

noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeMonicHorner
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeComplexity.IntegerWeightCode
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Job where
  p:Problem
  i:Fin p.x.count
  bits:Files.Word

def Job.coeff (j:Job):ℕ→ℤ:=fun a=>NativeBivariate.rowAt (j.p.coeffs j.i j.bits) (a/(j.p.x.n+1)) (a%(j.p.x.n+1))
def Job.request (j:Job):Files.Word:=pair j.p.x.source
  (pair (CircuitEncoding.Code.field (NativeDfsNetwork.Directory.Creation.originWidth j.p.x.count j.p.x.g.E) j.i.val) j.bits)
def Job.response (j:Job):Files.Word:=pair (tally (j.p.x.bounds j.i+1))
  (dataFile (j.p.x.bounds j.i+2) ((j.p.x.n+1)*j.p.x.ell) j.coeff)
def Job.resumed (j:Job):Files.Word:=pair j.response j.request
def Job.answer (j:Job):Files.Word:=
  NativeBivariateEvaluate.resultFile j.p.x.localBits (j.p.localValue j.i j.bits)

theorem widened_coefficients:Prints Job.resumed
    (fun j=>dataFile (j.p.x.localBits+1) ((j.p.x.n+1)*j.p.x.ell) j.coeff):=by
  have original:Prints Job.resumed (fun j=>j.p.x.source):=(copy Job.resumed).second.first
  have localheight:Prints Job.resumed (fun j=>tally (j.p.x.bounds j.i+1)):=(copy Job.resumed).first.first
  have input:Prints Job.resumed (fun j=>dataFile ((j.p.x.bounds j.i+1)+1) ((j.p.x.n+1)*j.p.x.ell) j.coeff):=
    (copy Job.resumed).first.second
  have width:Prints Job.resumed (fun j=>tally (j.p.x.localBits+1)):=
    (original.then_ (dimensions.2.2.2.2.2.1.reindex (fun j:Job=>j.p.x))).successor
  let ns:=fun j:Job=>![j.p.x.n+1,j.p.x.ell]
  have fields (i:Fin 2):Prints Job.resumed (fun j=>tally (ns j i)):=by
    fin_cases i
    · exact (original.then_ ((base_parameter 3).reindex (fun j:Job=>j.p.x))).successor
    · exact original.then_ ((parameter 0).reindex (fun j:Job=>j.p.x))
  have count:Prints Job.resumed (fun j=>tally ((j.p.x.n+1)*j.p.x.ell)):=
    (term Job.resumed (by decide:2≤252) ns fields ((.var 0:Term 2).times (.var 1))).congr
      (fun j=>by simp only [Term.times_value,Term.eval,ns,Matrix.cons_val])
  apply NativeSignedArray.resize Job.resumed (fun j=>j.p.x.bounds j.i+1)
    (fun j=>j.p.x.localBits+1) (fun j=>(j.p.x.n+1)*j.p.x.ell) Job.coeff _ localheight width count input
  intro j a _
  have h:(j.coeff a).natAbs≤2^(j.p.x.bounds j.i):=by
    unfold Job.coeff NativeBivariate.rowAt
    split_ifs with ht hi
    · exact j.p.height j.i j.bits ⟨a%(j.p.x.n+1),hi⟩ ⟨a/(j.p.x.n+1),ht⟩
    · simp only [Int.natAbs_zero,Nat.zero_le]
    · simp only [Int.natAbs_zero,Nat.zero_le]
  have pos:=Nat.two_pow_pos (j.p.x.bounds j.i)
  rw [pow_succ];omega

theorem single_value (j:Job):NativeBivariateEvaluate.value (j.p.x.radix+1) j.p.x.u (j.p.x.n+1) j.p.x.ell
    (NativeBivariate.rowAt (j.p.coeffs j.i j.bits))=j.p.localValue j.i j.bits:=
  NativeBivariate.evaluation_value _ _ _

theorem after_coefficients:Prints Job.resumed Job.answer:=by
  have old:Prints Job.resumed (fun j=>j.p.x.source):=(copy Job.resumed).second.first
  let v:=fun j:Job=>NativeBivariateEvaluate.params (j.p.x.radix+1) j.p.x.u (j.p.x.n+1) j.p.x.ell j.p.x.localBits
  have params (i:Fin 5):Prints Job.resumed (fun j=>tally (v j i)):=by
    fin_cases i
    · exact (old.then_ (dimensions.1.reindex (fun j:Job=>j.p.x))).successor
    · exact old.then_ (dimensions.2.1.reindex (fun j:Job=>j.p.x))
    · exact (old.then_ ((base_parameter 3).reindex (fun j:Job=>j.p.x))).successor
    · exact old.then_ ((parameter 0).reindex (fun j:Job=>j.p.x))
    · exact old.then_ (dimensions.2.2.2.2.2.1.reindex (fun j:Job=>j.p.x))
  have raw:Prints Job.resumed (fun j=>NativeBivariateEvaluate.rawFile j.p.x.localBits
      (j.p.x.n+1) j.p.x.ell (NativeBivariate.rowAt (j.p.coeffs j.i j.bits))):=widened_coefficients
  have prep:=frame Job.resumed (by decide:5≤252) v _ params raw
  obtain ⟨D,o,f,A,e,clk,out⟩:=NativeBivariateEvaluate.ordinary
  apply prep.raw clk
  intro j
  have h:=out (j.p.x.radix+1) j.p.x.u (j.p.x.n+1) j.p.x.ell j.p.x.localBits
    (NativeBivariate.rowAt (j.p.coeffs j.i j.bits))
    (by rw [single_value];exact local_small j.p j.i j.bits)
  rw [single_value] at h
  exact h

theorem local_evaluator (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀(j:Job) (t W:ℕ),
      FileCall.Returns D o (Fields.word j.request) (Fields.word j.response) t W→
      let P:=A*(j.request.length+j.response.length+1)^e
      ∃u≤P+t,FileCall.Returns Z z (Fields.word j.request) (Fields.word j.answer) u (P+W):=
  callback (copy Job.request) after_coefficients D o

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.after_coefficients
#print axioms Paper7.NativeBivariateD2.local_evaluator
