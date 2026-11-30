import Paper7.NativeCyclicLinear

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def literalPowerResult (w r dst len:Term h):Term h:=posT w r (nextT w r dst) len
def literalPower (w r value modulus flag dst len:Term h):Family h:=
  .seq (linearProgram w r value dst)
    (powerProgram w r dst modulus flag (nextT w r dst) len)

theorem literal_result_later (w r dst len:Term h) (v:Fin h→ℕ):
    dst.eval v+w.eval v*r.eval v≤(literalPowerResult w r dst len).eval v:=by
  simp only [literalPowerResult,pos_value,nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value]
  omega

theorem literal_powered (w r value modulus flag dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (large:1<n) (rlarge:1<r.eval v) (positive:0<w.eval v) (small:value.eval v<n)
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (fitExponent:n<2^len.eval v) (nf:modulus.eval v+w.eval v≤dst.eval v)
    (ff:flag.eval v+len.eval v≤dst.eval v)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (exponent:view m (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse):
    let out:=rows 0 m ((literalPower w r value modulus flag dst len).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out ((literalPowerResult w r dst len).eval v)
        ((cyclicLinear n (r.eval v) (value.eval v))^n):=by
  letI:NeZero (r.eval v):=⟨by omega⟩
  let start:=rows 0 m ((linearProgram w r value dst).rows v)
  have seed:=linear_written w r value dst v m n large rlarge positive small
  have p:(nextT w r dst).eval v=dst.eval v+w.eval v*r.eval v:=by
    simp only [nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have nnNow:view start (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m start (dst.eval v) _ _ seed.1 nf).trans nn
  have expNow:view start (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse:=
    (below_view m start (dst.eval v) _ _ seed.1 ff).trans exponent
  have run_:=powered w r dst modulus flag (nextT w r dst) len v start n n large
    (cyclicLinear n (r.eval v) (value.eval v)) fitModulus bounded fitExponent
    (by rw [p]) (by omega) (by omega) seed.2 nnNow expNow
  simp only [literalPower,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i (by omega)).trans (seed.1 i hi),run_.2⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.literal_powered
