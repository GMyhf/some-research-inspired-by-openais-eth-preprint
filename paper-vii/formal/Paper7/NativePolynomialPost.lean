import Paper7.NativeRadixFile
import Paper7.NativeSignedInput
import Paper7.NativeMonicHornerExact

namespace Paper7.NativePolynomialPost
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages.Preparation NativeComplexity.IntegerWeightCode

def encodedWidth (k N:Term h):Term h:=NativeSignedRadix.total k N
def encodedAt (k N dataEnd:Term h):Term h:=NativeSignedInput.output (encodedWidth k N) dataEnd
def radixBase (k N dataEnd:Term h):Term h:=(encodedAt k N dataEnd).plus (encodedWidth k N)
def digitsAt (k N dataEnd:Term h):Term h:=NativeSignedRadix.resultAt k N (radixBase k N dataEnd)
def accAt (k w N dataEnd:Term h):Term h:=(digitsAt k N dataEnd).plus (w.times N)
def program (k w N n coeff mag hlen flag dataEnd:Term h):Family h:=
  .seq (NativeSignedInput.family (encodedWidth k N) mag hlen flag dataEnd)
    (.seq (NativeSignedRadix.decodeProgram k w N (encodedAt k N dataEnd) (radixBase k N dataEnd))
      (NativeMonicHorner.program w n coeff (accAt k w N dataEnd) (digitsAt k N dataEnd) N))

theorem computed (k w N n coeff mag hlen flag dataEnd:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℤ)
    (bounds:∀j<N.eval v,(z j).natAbs<2^k.eval v)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤dataEnd.eval v)
    (mf:mag.eval v+hlen.eval v≤dataEnd.eval v) (ff:flag.eval v<dataEnd.eval v)
    (size:(evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z)).natAbs<2^hlen.eval v)
    (cb:∀j:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)))
    (mb:view m (mag.eval v) (hlen.eval v)=
      (BitStream.low (hlen.eval v) (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z)).natAbs []).reverse)
    (fb:m (flag.eval v)=PermissionDivisionSign.neg (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z))):
    let out:=rows 0 m ((program k w N n coeff mag hlen flag dataEnd).rows v)
    (∀j:ℕ,j<dataEnd.eval v → out j=m j) ∧
      ∀j:Fin (n.eval v+1),view out ((accAt k w N dataEnd).eval v+w.eval v*j.val) (w.eval v)=
        encode (w.eval v) (NativeMonicHorner.reduce c ((List.range (N.eval v)).map z) j:Word (w.eval v)):=by
  let s:=rows 0 m ((NativeSignedInput.family (encodedWidth k N) mag hlen flag dataEnd).rows v)
  let t:=rows 0 s ((NativeSignedRadix.decodeProgram k w N (encodedAt k N dataEnd) (radixBase k N dataEnd)).rows v)
  have ew:(encodedWidth k N).eval v=(k.eval v+1)*N.eval v:=by
    simp only [encodedWidth,NativeSignedRadix.total,Term.times_value,Term.plus,Term.eval,Bin.eval]
  have efit:dataEnd.eval v≤(encodedAt k N dataEnd).eval v:=by
    simp only [encodedAt,NativeSignedInput.output,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
      Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have rloc:(radixBase k N dataEnd).eval v=(encodedAt k N dataEnd).eval v+(k.eval v+1)*N.eval v:=by
    simp only [radixBase,Term.plus,Term.eval,Bin.eval,ew]
  have dloc:(digitsAt k N dataEnd).eval v=(radixBase k N dataEnd).eval v+2*((k.eval v+1)*N.eval v)+4:=by
    simp only [digitsAt,NativeSignedRadix.resultAt,NativeSignedRadix.sumAt,NativeSignedRadix.total,
      Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have aloc:(accAt k w N dataEnd).eval v=(digitsAt k N dataEnd).eval v+w.eval v*N.eval v:=by
    simp only [accAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have loaded:=NativeSignedInput.computed (encodedWidth k N) mag hlen flag dataEnd v m
    (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z)) mf ff size mb fb
  have raw:view s ((encodedAt k N dataEnd).eval v) ((k.eval v+1)*N.eval v)=
      encode ((k.eval v+1)*N.eval v)
        (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z):Word ((k.eval v+1)*N.eval v)):=by
    have h:=loaded.1
    rw [ew] at h
    exact h
  have decoded:=NativeSignedRadix.decoded k w N (encodedAt k N dataEnd) (radixBase k N dataEnd) v s z bounds
    (by rw [rloc]) raw
  have preserved:∀j:ℕ,j<dataEnd.eval v → t j=m j:=by
    intro j hj
    exact (decoded.1 j (by rw [rloc];omega)).trans (loaded.2 j hj)
  have coeffs:∀j:Fin (n.eval v+1),view t (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
    intro j
    apply (below_view m t (dataEnd.eval v) _ _ preserved ?_).trans (cb j)
    have h:=Nat.mul_le_mul_left (w.eval v) j.isLt
    rw [Nat.mul_succ] at h
    omega
  have reduced:=NativeMonicHorner.program_computed w n coeff (accAt k w N dataEnd) (digitsAt k N dataEnd) N v t c z
    (by omega) (by rw [aloc]) coeffs decoded.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun j hj=>(reduced.1 j (by omega)).trans (preserved j hj),reduced.2⟩

end Paper7.NativePolynomialPost
#print axioms Paper7.NativePolynomialPost.computed
