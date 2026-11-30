import Paper7.NativeRadixPrefix
import Paper7.NativeMonicArrayRun

namespace Paper7.NativeBivariatePost
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  NativeComplexity.IntegerWeightCode NativePolynomialPost

def program (k w U V n count coeff mag hlen flag dataEnd:Term h):Family h:=
  .seq (NativeRadixPrefix.program k w (U.times V) mag hlen flag dataEnd)
    (NativeMonicArray.family w n coeff (digitsAt k (U.times V) dataEnd) U
      (accAt k w (U.times V) dataEnd) count)

theorem computed (k w U V n count coeff mag hlen flag dataEnd:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℤ)
    (bounds:∀j<U.eval v*V.eval v,(z j).natAbs<2^k.eval v)
    (count_fit:count.eval v≤V.eval v)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤dataEnd.eval v)
    (mf:mag.eval v+hlen.eval v≤dataEnd.eval v) (ff:flag.eval v<dataEnd.eval v)
    (size:(evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (U.eval v*V.eval v)).map z)).natAbs<2^hlen.eval v)
    (cb:∀j:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)))
    (mb:view m (mag.eval v) (hlen.eval v)=
      (BitStream.low (hlen.eval v) (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (U.eval v*V.eval v)).map z)).natAbs []).reverse)
    (fb:m (flag.eval v)=PermissionDivisionSign.neg (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (U.eval v*V.eval v)).map z))):
    let out:=rows 0 m ((program k w U V n count coeff mag hlen flag dataEnd).rows v)
    (∀j:ℕ,j<dataEnd.eval v → out j=m j) ∧
      ∀t,t<count.eval v → ∀j:Fin (n.eval v+1),
        view out ((accAt k w (U.times V) dataEnd).eval v+(w.eval v*(n.eval v+1))*t+w.eval v*j.val) (w.eval v)=
          encode (w.eval v) (NativeMonicHorner.reduce c
            ((List.range (U.eval v)).map (fun i=>z (U.eval v*t+i))) j:Word (w.eval v)):=by
  let now:=rows 0 m ((NativeRadixPrefix.program k w (U.times V) mag hlen flag dataEnd).rows v)
  have prepare:=NativeRadixPrefix.decoded k w (U.times V) mag hlen flag dataEnd v m z
  simp only [Term.times_value] at prepare
  have decoded:=prepare bounds mf ff size mb fb
  have base_le:dataEnd.eval v≤(digitsAt k (U.times V) dataEnd).eval v:=by
    simp only [digitsAt,NativeSignedRadix.resultAt,NativeSignedRadix.sumAt,radixBase,encodedAt,
      encodedWidth,NativeSignedInput.output,NativeSignedRadix.total,PermissionGaussianNegate.oT,
      PermissionGaussianNegate.mT,Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have accv:(accAt k w (U.times V) dataEnd).eval v=(digitsAt k (U.times V) dataEnd).eval v+
      w.eval v*(U.eval v*V.eval v):=by simp only [accAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have coeffs:∀j:Fin (n.eval v+1),view now (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
    intro j
    apply (below_view m now (dataEnd.eval v) _ _ decoded.1 ?_).trans (cb j)
    have h:=Nat.mul_le_mul_left (w.eval v) j.isLt
    rw [Nat.mul_succ] at h
    omega
  have input:∀t<count.eval v,∀i<U.eval v,
      view now ((digitsAt k (U.times V) dataEnd).eval v+(w.eval v*U.eval v)*t+w.eval v*i) (w.eval v)=
        encode (w.eval v) (z (U.eval v*t+i):Word (w.eval v)):=by
    intro t ht i hi
    have bound:U.eval v*t+i<U.eval v*V.eval v:=by
      have h:=Nat.mul_le_mul_left (U.eval v) (show t+1≤V.eval v by omega)
      rw [Nat.mul_succ] at h
      omega
    have r:=decoded.2 (U.eval v*t+i) bound
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using r
  have fit:(digitsAt k (U.times V) dataEnd).eval v+(w.eval v*U.eval v)*count.eval v≤
      (accAt k w (U.times V) dataEnd).eval v:=by
    rw [accv,←Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ count_fit) _
  have one:=NativeMonicArray.executed w n coeff (digitsAt k (U.times V) dataEnd) U
    (accAt k w (U.times V) dataEnd) count v now c (fun t i=>z (U.eval v*t+i))
    (by omega) fit coeffs input
  simp only [program,Family.rows,rows_append]
  exact ⟨fun j hj=>(one.1 j (by omega)).trans (decoded.1 j hj),one.2⟩

end Paper7.NativeBivariatePost
#print axioms Paper7.NativeBivariatePost.computed
