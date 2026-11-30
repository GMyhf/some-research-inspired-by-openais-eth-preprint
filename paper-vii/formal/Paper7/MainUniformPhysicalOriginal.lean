import Paper7.MainUniformPhysicalRows

/-! Both binary words of every physical scalar literal are returned
by the same ordinary machine. Decoding the bytes gives exactly the
Taylor coefficient, including its constant and positive-order pieces. -/
noncomputable section
namespace Paper7.MainUniform.Physical.Query
open Scope NativeDfsControl NativeDfsControl.Files NativeBinary Numbers MainLayout PhysicalChart Polynomial
open NativeHermiteMachine.Coefficients
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def answer (p:Query):Files.Word:=encode p.W (p.numerator:FinitePrecision.Word p.W)++encode p.W (p.denominator:FinitePrecision.Word p.W)
def numRead (p:Query):ℤ:=readSigned p.W (p.answer.take p.W)
def denRead (p:Query):ℤ:=readSigned p.W (p.answer.drop p.W)
def fraction (p:Query):ℚ:=(p.numRead:ℚ)/(p.denRead:ℚ)
def rowPolynomial (p:Query):ℚ[X]:=p.c.packing.physicalRow (alternator p.lo p.k) MainLayout.node p.i p.v

theorem computed:Computes file answer:=num.append den
theorem signed_fit (q:ℕ) (z:ℤ) (h:|z|≤(2:ℤ)^shiftedBits q):2*z.natAbs<2^Walk.precision q:=by
  have u:z.natAbs≤2^shiftedBits q:=by exact_mod_cast ((Int.natCast_natAbs z) ▸ h:((z.natAbs:ℕ):ℤ)≤2^shiftedBits q)
  have pos:=Nat.two_pow_pos (shiftedBits q)
  rw [Walk.precision,pow_succ,pow_succ];omega

theorem decoded (p:Query):p.numRead=p.numerator ∧ p.denRead=p.denominator:=by
  letI : NeZero p.c.Q:=⟨Nat.ne_of_gt p.c.nodes⟩
  have node_:|(p.t:ℤ)|≤p.c.Q:=by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast p.node.isLt
  have n:=signed_fit _ _ (physical_height p.c.packing p.t node_ p.lo p.k p.interval p.i p.v p.j)
  have d:=signed_fit _ _ (PhysicalWord.denominator_height p.c.Q p.k ((Nat.le_add_left _ _).trans p.interval))
  have length_:(encode p.W (p.numerator:FinitePrecision.Word p.W)).length=p.W:=encode_length _
  simp only [numRead,denRead,answer,List.take_left' length_,List.drop_left' length_]
  exact ⟨read_word p.W _ n,read_word p.W _ d⟩

theorem exact_value (p:Query):0<p.denRead ∧ p.fraction=(taylor (p.t:ℚ) p.rowPolynomial).coeff p.j:=by
  obtain ⟨n,d⟩:=p.decoded
  have pos:0<p.denominator:=by unfold denominator;positivity
  refine ⟨d ▸ pos,?_⟩
  unfold fraction;rw [n,d]
  apply (div_eq_iff (ne_of_gt (show (0:ℚ)<(p.denominator:ℚ) by exact_mod_cast pos))).mpr
  letI : NeZero p.c.Q:=⟨Nat.ne_of_gt p.c.nodes⟩
  have rational_:=PhysicalChart.rational p.c.packing p.t p.lo p.k p.i p.v p.j
  simpa only [numerator,denominator,rowPolynomial,Int.cast_natCast,mul_comm] using rational_

theorem pieces (p:Query):
    (C (p.rowPolynomial.eval (p.t:ℚ))).coeff p.j=(if p.j=0 then p.fraction else 0) ∧
    ((taylor (p.t:ℚ) p.rowPolynomial).divX*X).coeff p.j=(if p.j=0 then 0 else p.fraction):=by
  rw [p.exact_value.2]
  cases h:p.j with
  | zero=>simp
  | succ z=>simp [coeff_mul_X,coeff_divX]

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Query,
    let P:=A*(p.file.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word p.file) (Fields.word p.answer) t P ∧
    p.numRead=p.numerator ∧ p.denRead=p.denominator ∧ 0<p.denRead ∧
    p.fraction=(taylor (p.t:ℚ) p.rowPolynomial).coeff p.j ∧
    (C (p.rowPolynomial.eval (p.t:ℚ))).coeff p.j=(if p.j=0 then p.fraction else 0) ∧
    ((taylor (p.t:ℚ) p.rowPolynomial).divX*X).coeff p.j=(if p.j=0 then 0 else p.fraction):=by
  obtain ⟨D,o,A,e,go⟩:=computed;refine ⟨D,o,A,e,?_⟩;intro p
  obtain ⟨t,ht,ok⟩:=go p
  exact ⟨t,ht,ok,p.decoded.1,p.decoded.2,p.exact_value.1,p.exact_value.2,p.pieces⟩

end Paper7.MainUniform.Physical.Query
#print axioms Paper7.MainUniform.Physical.Query.decoded
#print axioms Paper7.MainUniform.Physical.Query.original
