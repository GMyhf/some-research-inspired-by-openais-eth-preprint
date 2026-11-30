import Paper7.NativeAlgebraD2Size

/-! The final machine reads the exact signed CRT reply at the CRT's own
width, restores all polynomial digits, and reduces by the originally
supplied monic relation. It writes every coordinate and its signed width. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeMonicHorner
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem modulus_file:Prints Given.source (fun x=>coefficients x.width x.n x.modulus):=by
  have read:Prints Given.source (fun x=>dataFile ((x.fb+1)+1) (x.n+1) (extension x.modulus)):=
    (copy Given.source).second.second.first
  have small (x:Given) (j:ℕ) (hj:j<x.n+1):(extension x.modulus j).natAbs<2^(x.fb+1):=by
    rw [extension,dif_pos hj]
    have h:=x.modulusHeight ⟨j,hj⟩
    change (x.modulus ⟨j,hj⟩).natAbs≤2^x.fb at h
    have pos:=Nat.two_pow_pos x.fb
    rw [pow_succ];omega
  exact NativeSignedArray.resize Given.source (fun x=>x.fb+1) Given.width (fun x=>x.n+1)
    (fun x=>extension x.modulus) small (parameter 4).successor dimensions.2.2.1
    (parameter 3).successor read

def Problem.returned (p:Problem):Files.Word:=
  pair (NativeCRTIntegerFile.file p.x.budget p.answer) p.x.source

theorem crt_room (B:ℕ):B≤NativeIntegerCRT.width B:=by
  unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap
  have low:B+2≤(B+2)^2:=by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  let t:=16*(B+2)^2+1
  have high:t≤t^2:=by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by unfold t;omega)
  have mid:B≤t:=by unfold t;omega
  exact mid.trans (high.trans (Nat.le_succ _))

theorem normalized:Prints Problem.returned
    (fun p=>coefficients p.x.width p.x.n p.coordinates):=by
  let old:Prints Problem.returned (fun p=>p.x.source):=(copy Problem.returned).second
  let v:=fun p:Problem=>NativePolynomialPost.params p.x.radix p.x.width p.x.length_ p.x.n
    (NativeIntegerCRT.width p.x.budget)
  have params (j:Fin 5):Prints Problem.returned (fun p=>tally (v p j)):=by
    fin_cases j
    · exact old.then_ (dimensions.1.reindex Problem.x)
    · exact old.then_ (dimensions.2.2.1.reindex Problem.x)
    · exact old.then_ (dimensions.2.1.reindex Problem.x)
    · exact old.then_ ((parameter 3).reindex Problem.x)
    · exact old.then_ (dimensions.2.2.2.2.2.reindex Problem.x)
  have raw:Prints Problem.returned (fun p=>NativePolynomialPost.rawFile p.x.width p.x.n
      (NativeIntegerCRT.width p.x.budget) p.x.modulus p.answer):=
    (old.then_ (modulus_file.reindex Problem.x)).append (copy Problem.returned).first
  have prep:=frame Problem.returned (by decide:5≤252) v _ params raw
  obtain ⟨D,o,f,A,e,clk,out⟩:=NativePolynomialPost.ordinary
  apply prep.raw clk
  intro p
  have size:p.answer.natAbs<2^(NativeIntegerCRT.width p.x.budget):=
    (answer_small p).trans_le (Nat.pow_le_pow_right (by decide) (crt_room p.x.budget))
  have eq:=out p.x.radix p.x.width p.x.length_ p.x.n (NativeIntegerCRT.width p.x.budget)
    p.x.modulus p.polynomial.coeff (fun j _=>balanced_digits p j)
    (by rw [all_digits];exact size)
  rw [all_digits] at eq
  exact eq

theorem postprocessor:Prints Problem.returned Problem.output:=
  ((copy Problem.returned).second.then_ (dimensions.2.2.1.reindex Problem.x)).both normalized

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.modulus_file
#print axioms Paper7.NativeAlgebraD2.postprocessor
