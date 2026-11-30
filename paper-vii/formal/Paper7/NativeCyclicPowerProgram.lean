import Paper7.NativeCyclicSeed
import Paper7.NativePublicJetLiteral

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def powerProgram (w r a modulus flag d len:Term h):Family h:=
  .seq (unitProgram w r d) (powerLoop w r a modulus flag d len)

theorem powered (w r a modulus flag d len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n N:ℕ) (large:1<n) [NeZero (r.eval v)] (x:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (fitExponent:N<2^len.eval v)
    (af:a.eval v+w.eval v*r.eval v≤d.eval v)
    (nf:modulus.eval v+w.eval v≤d.eval v) (ff:flag.eval v+len.eval v≤d.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (exponent:view m (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) N []).reverse):
    let out:=rows 0 m ((powerProgram w r a modulus flag d len).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out ((posT w r d len).eval v) (x^N):=by
  letI:NeZero n:=⟨by omega⟩
  let start:=rows 0 m ((unitProgram w r d).rows v)
  have seed:=unit_written w r d v m n large
  have xnow:=kept _ _ m start (d.eval v) _ x seed.1 af xb
  have nnow:view start (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m start (d.eval v) _ _ seed.1 nf).trans nn
  have numbers:NativeJetBinaryPower.number (fun i=>start (flag.eval v+i:ℕ)) (len.eval v)=N:=by
    have same:NativeJetBinaryPower.number (fun i=>start (flag.eval v+i:ℕ)) (len.eval v)=
        NativeJetBinaryPower.number (fun i=>m (flag.eval v+i:ℕ)) (len.eval v):=
      NativeJetBinaryPower.number_congr _ _ _ (fun i hi=>seed.1 _ (by omega))
    rw [same,NativePublicJet.number_view,exponent,NativeJetBinaryPower.padded_exact _ _ fitExponent]
  have run_:=power_iterated w r a modulus flag d len v start n x fitModulus bounded af nf ff
    xnow seed.2 nnow (len.eval v) le_rfl
  rw [numbers] at run_
  simp only [powerProgram,Family.rows,rows_append,pos_value,powerLoop]
  exact ⟨fun i hi=>(run_.1 i hi).trans (seed.1 i hi),run_.2⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.powered
