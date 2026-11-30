import Paper7.NativeRationalD2Values

/-! The source rational program is called at its original coordinate width.
Measure its two returned fields, sign-extend the true numerator and the
positive denominator, and compute the odd inverse and rescaled residue.
No residue, reduced fraction, or derived precision is supplied by it. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeBinary FinitePrecision NativeMonicHorner CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Job where
  p:Problem
  i:Fin p.x.count
  bits:Files.Word

def Job.b (j:Job):=j.p.x.bounds j.i
def Job.a (j:Job):=j.p.a j.i j.bits
def Job.d (j:Job):=j.p.d j.i j.bits
def Job.ports (j:Job):Files.Word:=pair
  (CircuitEncoding.Code.field (NativeDfsNetwork.Directory.Creation.originWidth j.p.x.count j.p.x.g.E) j.i.val) j.bits
def Job.old (j:Job):Files.Word:=pair j.p.x.source j.ports
def Job.request (j:Job):Files.Word:=pair j.p.x.base j.ports
def Job.first (j:Job):Files.Word:=encode (j.b+2) (j.a:Word (j.b+2))
def Job.second (j:Job):Files.Word:=BitStream.low (j.b+2) j.d []
def Job.response (j:Job):Files.Word:=pair j.first j.second
def Job.after (j:Job):Files.Word:=pair j.response j.old
def Job.answer (j:Job):Files.Word:=j.p.sign j.i j.bits::j.p.magnitude j.i j.bits
def Job.value (j:Job) (k:ℕ):ℤ:=if k=0 then j.a else j.d

theorem data_two (j:Job) (w:ℕ):dataFile w 2 j.value=NativeRationalLocalFile.rawFile w j.a j.d:=by
  change encode w (j.value 0:Word w)++(encode w (j.value 1:Word w)++[])=_
  rw [show j.value 0=j.a by rfl,show j.value 1=(j.d:ℤ) by rfl,Int.cast_natCast,encode_cast,List.append_nil];rfl

theorem question:Prints Job.old Job.request:=((copy Job.old).first.second).both (copy Job.old).second

theorem answer_file:Prints Job.after Job.answer:=by
  have old:Prints Job.after (fun j=>j.p.x.source):=(copy Job.after).second.first
  have first:Prints Job.after Job.first:=(copy Job.after).first.first
  have second:Prints Job.after Job.second:=(copy Job.after).first.second
  have b2:Prints Job.after (fun j=>tally (j.b+2)):=first.length_.congr (fun j=>congrArg tally (encode_length ..))
  have b1:=b2.then_ (predecessor (fun j:Job=>j.b+1))
  have b:=b1.then_ (predecessor Job.b)
  have P:=old.then_ (dimensions.1.reindex (fun j:Job=>j.p.x))
  have bytes:Prints Job.after (fun j=>dataFile (j.b+2) 2 j.value):=
    (first.append second).congr (fun j=>(data_two j _).symm)
  have small (j:Job) (k:ℕ) (_:k<2) : (j.value k).natAbs<2^(j.b+1):=by
    have bound:(j.value k).natAbs≤2^j.b:=by
      by_cases h:k=0
      · rw [Job.value,if_pos h];exact j.p.num_bound j.i (readPort j.bits)
      · rw [Job.value,if_neg h];exact j.p.den_bound j.i (readPort j.bits)
    exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have wide:Prints Job.after (fun j=>NativeRationalLocalFile.rawFile j.p.x.P j.a j.d):=
    (NativeSignedArray.resize Job.after (fun j=>j.b+1) (fun j=>j.p.x.P) (fun _=>2)
      Job.value small b1 P (constant _ (tally 2)) bytes).congr (fun j=>data_two j _)
  have pars (k:Fin 2):Prints Job.after (fun j=>tally ((NativeRationalLocalFile.params j.p.x.P j.b) k)):=by
    fin_cases k <;>first | exact P | exact b
  have req:=frame Job.after (by decide:2≤252) (fun j=>NativeRationalLocalFile.params j.p.x.P j.b) _ pars wide
  obtain ⟨D,o,f,A,e,clk,emit⟩:=NativeRationalLocalFile.ordinary
  exact req.raw clk (fun j=>emit j.p.x.P j.b j.a j.d (j.p.positive j.i (readPort j.bits))
    (j.p.den_bound j.i (readPort j.bits)) (local_width j.p j.i))

theorem local_evaluator (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀(j:Job) (t W:ℕ),
      FileCall.Returns D o (Fields.word j.request) (Fields.word j.response) t W→
      let P:=A*(j.old.length+j.response.length+1)^e
      ∃u≤P+t,FileCall.Returns Z z (Fields.word j.old) (Fields.word j.answer) u (P+W):=
  callback question answer_file D o

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.local_evaluator
