import Paper7.NativeBivariateD2Source
import Paper7.NativeAlgebraD2Values
import Paper7.NativeBivariateEntryHeight

noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeBinary Polynomial
open NativeComplexity.IntegerWeightCode
open scoped BigOperators Polynomial

def Given.spins (x:Given) (σ:Fin x.g.E→Bool) (i:Fin x.count):Files.Word:=x.toGiven.spins σ i

theorem actual_port (x:Given) (q:ℕ) (f:Entry x.g) (σ:Fin x.g.E→Bool) (i:Fin x.count):
    (Query.mk (problem ⟨x.g,q,x.source⟩ f).geom σ i).ports=x.spins σ i:=
  (combined_port (problem ⟨x.g,q,x.source⟩ f).geom (fun _ bs=>bs) σ i).symm

theorem source_value (x:Given) (f:Entry x.g) (σ:Fin x.g.E→Bool) (i:Fin x.count):
    value x.g f i σ=f i (x.spins σ i):=by
  rw [actual_value ⟨x.g,3,x.source⟩ f i σ,actual_port]

structure Problem where
  data:Given
  coeffs:Fin data.count→Files.Word→Fin (data.n+1)→Fin data.ell→ℤ
  height:∀i bs j t,(coeffs i bs j t).natAbs≤2^(data.bounds i)

abbrev Problem.x (p:Problem):=p.data
def Problem.coefficients (p:Problem) (i:Fin p.x.count) (σ:Fin p.x.g.E→Bool):Fin (p.x.n+1)→Fin p.x.ell→ℤ:=
  p.coeffs i (p.x.spins σ i)
def Problem.polynomial (p:Problem):ℤ[X]:=NativeBivariate.contraction p.x.u p.coefficients
def Problem.localValue (p:Problem):Entry p.x.g:=fun i bs=>
  (NativeBivariate.entry p.x.u (p.coeffs i bs)).eval ((2:ℤ)^(p.x.radix+1))
def Problem.answer (p:Problem):ℤ:=p.polynomial.eval ((2:ℤ)^(p.x.radix+1))
def Problem.sign (p:Problem):Sign p.x.g:=fun i bs=>NativeJetInteger.sign (p.localValue i bs)
def Problem.magnitude (p:Problem):Magnitude p.x.g:=fun i bs=>
  (BitStream.low (p.x.localBits+1) (p.localValue i bs).natAbs []).reverse
def Problem.coordinates (p:Problem) (t:ℕ):Fin (p.x.n+1)→ℤ:=
  NativeMonicHorner.reduce p.x.modulus ((List.range p.x.u).map (fun j=>p.polynomial.coeff (p.x.u*t+j)))
def Problem.output (p:Problem):Files.Word:=pair (tally p.x.precision)
  (NativeBivariatePost.resultFile p.x.precision p.x.u p.x.n p.x.ell p.x.modulus p.polynomial.coeff)

theorem coefficient_height (p:Problem):
    ∀i σ j t,(p.coefficients i σ j t).natAbs≤2^(p.x.bounds i):=fun i σ j t=>p.height i (p.x.spins σ i) j t

theorem local_small (p:Problem) (i:Fin p.x.count) (bs:Files.Word):
    (p.localValue i bs).natAbs<2^p.x.localBits:=by
  let c:Fin p.x.count→(Fin p.x.g.E→Bool)→Fin (p.x.n+1)→Fin p.x.ell→ℤ:=fun j _=>p.coeffs j bs
  have count:0<p.x.count:=Nat.zero_lt_of_lt i.isLt
  have de:p.x.n+1≤p.x.u:=by
    simpa only [Nat.add_sub_cancel] using NativeBivariate.original_dimensions p.x.count (p.x.n+1) count (by omega)
  have h:=NativeBivariate.local_bits c p.x.bounds (fun j _ k t=>p.height j bs k t)
    p.x.u de (by unfold Given.u;omega) p.x.positive i (fun _=>false)
  simp only [radixBits_eq] at h
  change 2*(p.localValue i bs).natAbs<2^p.x.localBits at h
  omega

theorem decoded (p:Problem):entries p.sign p.magnitude=p.localValue:=by
  funext i bs
  have small:(p.localValue i bs).natAbs<2^(p.x.localBits+1):=
    (local_small p i bs).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  change NativeJetInteger.integer (NativeJetInteger.sign (p.localValue i bs))
    ((BitStream.low (p.x.localBits+1) (p.localValue i bs).natAbs []).reverse)=_
  have same:=NativeJetInteger.canonical (p.localValue i bs)
  rw [NativeJetInteger.integer,NativeJetBinaryPower.binary_value] at same
  rw [NativeJetInteger.integer,NativeJetBinaryPower.padded_exact _ _ small]
  exact same

theorem local_at (p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count):
    value p.x.g p.localValue i σ=(NativeBivariate.entry p.x.u (p.coefficients i σ)).eval ((2:ℤ)^(p.x.radix+1)):=
  source_value p.x p.localValue σ i

theorem evaluated (p:Problem):
    NativeNetwork.contraction (network p.x.g (entries p.sign p.magnitude))=p.answer:=by
  rw [decoded,←integer_value]
  rw [show value p.x.g p.localValue=(fun i σ=>(NativeBivariate.entry p.x.u (p.coefficients i σ)).eval ((2:ℤ)^(p.x.radix+1))) from
    funext (fun i=>funext (fun σ=>local_at p σ i))]
  simp only [Problem.answer,Problem.polynomial,NativeBivariate.contraction,eval_finset_sum,eval_prod,
    NativeIntegerMonomial.contraction]
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  · intro σ _
    apply Finset.prod_congr
    · ext i;simp only [Finset.mem_univ]
    · intro i _;rfl

theorem padded (x:Given):x.count*(x.ell-1)+1≤x.v:=by
  have positive:=x.positive
  unfold Given.v;omega

theorem answer_small (p:Problem):p.answer.natAbs<2^p.x.budget:=by
  have h:=NativeBivariate.encoded_size p.coefficients p.x.bounds (coefficient_height p)
  simp only [radixBits_eq,Nat.add_sub_cancel] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (p.x.radix+1) (Nat.mul_le_mul_left p.x.u (padded p.x))))

theorem balanced_digits (p:Problem) (j:ℕ):(p.polynomial.coeff j).natAbs<2^p.x.radix:=by
  simpa only [Nat.add_sub_cancel] using NativeBivariate.balanced p.coefficients p.x.bounds (coefficient_height p) j

theorem degree_bound (p:Problem):p.polynomial.natDegree<p.x.length_:=by
  have h:=NativeBivariate.code_degree p.coefficients
  simp only [Nat.add_sub_cancel] at h
  exact h.trans_le (Nat.mul_le_mul_left p.x.u (padded p.x))

theorem all_digits (p:Problem):
    evalDigits ((2^(p.x.radix+1):ℕ):ℤ) ((List.range p.x.length_).map p.polynomial.coeff)=p.answer:=by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    NativeSignedRadix.polynomial_digits p.polynomial p.x.length_ (degree_bound p) ((2^(p.x.radix+1):ℕ):ℤ)

theorem original_coordinates (p:Problem) {S:Type} [CommRing S] [Algebra ℤ S]
    (u z:S) (relation:aeval u p.x.f=0) (nilpotent:z^p.x.ell=0)
    (characteristic:(2:S)^p.x.precision=0):
    (∑t∈Finset.range p.x.ell,∑i:Fin (p.x.n+1),
      (((p.coordinates t i:FinitePrecision.Word p.x.precision).val:ℕ):S)*u^i.val*z^t)=
      NativeBivariate.value p.coefficients u z:=
  NativeBivariate.quotient_all p.coefficients p.x.f p.x.monic p.x.degree u z relation nilpotent p.x.precision characteristic

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.evaluated
#print axioms Paper7.NativeBivariateD2.original_coordinates
