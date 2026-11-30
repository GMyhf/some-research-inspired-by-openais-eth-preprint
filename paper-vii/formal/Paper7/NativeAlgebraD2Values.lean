import Paper7.NativeAlgebraD2Source

/-! The polynomial being decoded is the unreduced contraction of the
original network. Local evaluation and quotient reduction are separate
ring maps, and no map from the quotient to the chosen integer radix is
assumed. Zero-edge graphs and isolated tensor vertices are included. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeBinary Polynomial
open NativeComplexity.IntegerWeightCode
open scoped BigOperators Polynomial

def Given.spins (x:Given) (σ:Fin x.g.E→Bool) (i:Fin x.count):Files.Word:=
  rowEntry x.g.x x.g.y (fun _ bs=>bs) (fun _ bs=>bs) σ i

theorem actual_port (x:Given) (q:ℕ) (f:Entry x.g) (σ:Fin x.g.E→Bool) (i:Fin x.count):
    (Query.mk (problem ⟨x.g,q,x.source⟩ f).geom σ i).ports=x.spins σ i:=
  (combined_port (problem ⟨x.g,q,x.source⟩ f).geom (fun _ bs=>bs) σ i).symm

theorem source_value (x:Given) (f:Entry x.g) (σ:Fin x.g.E→Bool) (i:Fin x.count):
    value x.g f i σ=f i (x.spins σ i):=by
  rw [actual_value ⟨x.g,3,x.source⟩ f i σ,actual_port]

structure Problem where
  data:Given
  coeffs:Fin data.count→Files.Word→Fin (data.n+1)→ℤ
  height:∀i bs j,(coeffs i bs j).natAbs≤2^(data.bounds i)

abbrev Problem.x (p:Problem):=p.data
def Problem.coefficients (p:Problem) (i:Fin p.x.count) (σ:Fin p.x.g.E→Bool):Fin (p.x.n+1)→ℤ:=
  p.coeffs i (p.x.spins σ i)
def Problem.polynomial (p:Problem):ℤ[X]:=contraction p.coefficients
def Problem.localValue (p:Problem):Entry p.x.g:=fun i bs=>(entry (p.coeffs i bs)).eval ((2:ℤ)^(p.x.radix+1))
def Problem.answer (p:Problem):ℤ:=p.polynomial.eval ((2:ℤ)^(p.x.radix+1))
def Problem.sign (p:Problem):Sign p.x.g:=fun i bs=>NativeJetInteger.sign (p.localValue i bs)
def Problem.magnitude (p:Problem):Magnitude p.x.g:=fun i bs=>
  (BitStream.low (p.x.localBits+1) (p.localValue i bs).natAbs []).reverse
def Problem.coordinates (p:Problem):Fin (p.x.n+1)→ℤ:=
  NativeMonicHorner.reduce p.x.modulus ((List.range p.x.length_).map p.polynomial.coeff)
def Problem.output (p:Problem):Files.Word:=
  pair (tally p.x.width) (NativeMonicHorner.coefficients p.x.width p.x.n p.coordinates)

theorem coefficient_height (p:Problem):
    ∀i σ j,(p.coefficients i σ j).natAbs≤2^(p.x.bounds i):=fun i σ j=>p.height i (p.x.spins σ i) j

theorem local_small (p:Problem) (i:Fin p.x.count) (bs:Files.Word):
    (p.localValue i bs).natAbs<2^p.x.localBits:=by
  let c:Fin p.x.count→(Fin p.x.g.E→Bool)→Fin (p.x.n+1)→ℤ:=fun j _=>p.coeffs j bs
  have h:=original_entry_bits c p.x.bounds (fun j _ k=>p.height j bs k) i (fun _=>false)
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
    value p.x.g p.localValue i σ=(entry (p.coefficients i σ)).eval ((2:ℤ)^(p.x.radix+1)):=
  source_value p.x p.localValue σ i

theorem evaluated (p:Problem):
    NativeNetwork.contraction (network p.x.g (entries p.sign p.magnitude))=p.answer:=by
  rw [decoded,←integer_value]
  rw [show value p.x.g p.localValue=(fun i σ=>(entry (p.coefficients i σ)).eval ((2:ℤ)^(p.x.radix+1))) from
    funext (fun i=>funext (fun σ=>local_at p σ i))]
  exact (eval_contraction p.coefficients ((2:ℤ)^(p.x.radix+1))).symm

theorem answer_small (p:Problem):p.answer.natAbs<2^p.x.budget:=by
  have h:=encoded_size p.coefficients p.x.bounds (coefficient_height p)
  simpa only [radixBits_eq,Nat.add_sub_cancel] using h

theorem balanced_digits (p:Problem) (j:ℕ):(p.polynomial.coeff j).natAbs<2^p.x.radix:=
  balanced p.coefficients p.x.bounds (coefficient_height p) j

theorem degree_bound (p:Problem):p.polynomial.natDegree<p.x.length_:=by
  have h:=NativeIntegerPolynomial.degree_bound p.coefficients
  simpa only [Nat.add_sub_cancel] using Nat.lt_succ_of_le h

theorem all_digits (p:Problem):
    evalDigits ((2^(p.x.radix+1):ℕ):ℤ) ((List.range p.x.length_).map p.polynomial.coeff)=p.answer:=by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    NativeSignedRadix.polynomial_digits p.polynomial p.x.length_ (degree_bound p) ((2^(p.x.radix+1):ℕ):ℤ)

theorem original_coordinates (p:Problem):
    (∀i:Fin (p.x.n+1),NativeIntegerCRT.centered (2^p.x.width)
      ((p.coordinates i:FinitePrecision.Word p.x.width).val)=p.coordinates i) ∧
    aeval (AdjoinRoot.root p.x.f) (PermissionCompanion.poly p.coordinates)=
      aeval (AdjoinRoot.root p.x.f) p.polynomial:=
  NativeIntegerPolynomial.original_coordinates p.x.f p.x.monic p.x.degree p.coefficients
    p.x.bounds p.x.fb (coefficient_height p) p.x.modulusHeight

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.evaluated
#print axioms Paper7.NativeAlgebraD2.original_coordinates
