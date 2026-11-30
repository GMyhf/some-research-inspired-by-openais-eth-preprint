import Paper7.NativeBivariateD2Size
import Paper7.NativeAlgebraD2Post

noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeMonicHorner
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem modulus_file:Prints Given.source (fun x=>coefficients x.precision x.n x.modulus):=by
  have read:Prints Given.source (fun x=>dataFile ((x.fb+1)+1) (x.n+1) (extension x.modulus)):=
    (copy Given.source).first.second.second.first
  have small (x:Given) (j:ℕ) (hj:j<x.n+1):(extension x.modulus j).natAbs<2^(x.fb+1):=by
    rw [extension,dif_pos hj]
    have h:=x.modulusHeight ⟨j,hj⟩
    change (x.modulus ⟨j,hj⟩).natAbs≤2^x.fb at h
    have pos:=Nat.two_pow_pos x.fb
    rw [pow_succ];omega
  exact NativeSignedArray.resize Given.source (fun x=>x.fb+1) Given.precision (fun x=>x.n+1)
    (fun x=>extension x.modulus) small (base_parameter 4).successor (parameter 1)
    (base_parameter 3).successor read

def Problem.returned (p:Problem):Files.Word:=
  pair (NativeCRTIntegerFile.file p.x.budget p.answer) p.x.source

theorem normalized:Prints Problem.returned
    (fun p=>NativeBivariatePost.resultFile p.x.precision p.x.u p.x.n p.x.ell p.x.modulus p.polynomial.coeff):=by
  let old:Prints Problem.returned (fun p=>p.x.source):=(copy Problem.returned).second
  let v:=fun p:Problem=>NativeBivariatePost.params p.x.radix p.x.precision p.x.u p.x.v p.x.n p.x.ell
    (NativeIntegerCRT.width p.x.budget)
  have params (j:Fin 7):Prints Problem.returned (fun p=>tally (v p j)):=by
    fin_cases j
    · exact old.then_ (dimensions.1.reindex Problem.x)
    · exact old.then_ ((parameter 1).reindex Problem.x)
    · exact old.then_ (dimensions.2.1.reindex Problem.x)
    · exact old.then_ (dimensions.2.2.1.reindex Problem.x)
    · exact old.then_ ((base_parameter 3).reindex Problem.x)
    · exact old.then_ ((parameter 0).reindex Problem.x)
    · exact old.then_ (dimensions.2.2.2.2.2.2.reindex Problem.x)
  have raw:Prints Problem.returned (fun p=>NativePolynomialPost.rawFile p.x.precision p.x.n
      (NativeIntegerCRT.width p.x.budget) p.x.modulus p.answer):=
    (old.then_ (modulus_file.reindex Problem.x)).append (copy Problem.returned).first
  have prep:=frame Problem.returned (by decide:7≤252) v _ params raw
  obtain ⟨D,o,f,A,e,clk,out⟩:=NativeBivariatePost.ordinary
  apply prep.raw clk
  intro p
  have size:p.answer.natAbs<2^(NativeIntegerCRT.width p.x.budget):=
    (answer_small p).trans_le (Nat.pow_le_pow_right (by decide) (NativeAlgebraD2.crt_room p.x.budget))
  have fit:p.x.ell≤p.x.v:=by unfold Given.v;omega
  have eq:=out p.x.radix p.x.precision p.x.u p.x.v p.x.n p.x.ell (NativeIntegerCRT.width p.x.budget)
    p.x.modulus p.polynomial.coeff (fun j _=>balanced_digits p j) fit
    (by rw [show p.x.u*p.x.v=p.x.length_ from rfl,all_digits];exact size)
  rw [show p.x.u*p.x.v=p.x.length_ from rfl,all_digits] at eq
  exact eq

theorem postprocessor:Prints Problem.returned Problem.output:=
  ((copy Problem.returned).second.then_ ((parameter 1).reindex Problem.x)).both normalized

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.modulus_file
#print axioms Paper7.NativeBivariateD2.postprocessor
