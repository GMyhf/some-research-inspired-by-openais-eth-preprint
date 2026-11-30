import Paper7.NativePolynomialPost

namespace Paper7.NativeRadixPrefix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  NativeComplexity.IntegerWeightCode NativePolynomialPost

def program (k w N mag hlen flag dataEnd:Term h):Family h:=
  .seq (NativeSignedInput.family (encodedWidth k N) mag hlen flag dataEnd)
    (NativeSignedRadix.decodeProgram k w N (encodedAt k N dataEnd) (radixBase k N dataEnd))

theorem decoded (k w N mag hlen flag dataEnd:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (z:ℕ→ℤ)
    (bounds:∀j<N.eval v,(z j).natAbs<2^k.eval v)
    (mf:mag.eval v+hlen.eval v≤dataEnd.eval v) (ff:flag.eval v<dataEnd.eval v)
    (size:(evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z)).natAbs<2^hlen.eval v)
    (mb:view m (mag.eval v) (hlen.eval v)=
      (BitStream.low (hlen.eval v) (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z)).natAbs []).reverse)
    (fb:m (flag.eval v)=PermissionDivisionSign.neg (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map z))):
    let out:=rows 0 m ((program k w N mag hlen flag dataEnd).rows v)
    (∀j:ℕ,j<dataEnd.eval v → out j=m j) ∧
      ∀j<N.eval v,view out ((digitsAt k N dataEnd).eval v+w.eval v*j) (w.eval v)=
        encode (w.eval v) (z j:Word (w.eval v)):=by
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
  simp only [program,Family.rows,rows_append]
  exact ⟨preserved,decoded.2⟩

end Paper7.NativeRadixPrefix
#print axioms Paper7.NativeRadixPrefix.decoded
