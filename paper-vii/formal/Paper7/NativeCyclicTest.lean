import Paper7.NativeCyclicLinearPower
import Paper7.NativeCyclicTarget

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def testLeft (w r dst len:Term h):Term h:=literalPowerResult w r dst len
def testRightSeed (w r dst len:Term h):Term h:=nextT w r (testLeft w r dst len)
def testRight (w r dst len:Term h):Term h:=literalPowerResult w r (testRightSeed w r dst len) len
def testResult (w r dst len:Term h):Term h:=nextT w r (testRight w r dst len)

def testProgram (w r value modulus flag dst len:Term h):Family h:=
  .seq (literalPower w r value modulus flag dst len)
    (.seq (literalPower w r (Term.constant 0) modulus flag (testRightSeed w r dst len) len)
      (.seq (NativePublicWord.fill w value (testRight w r dst len) (testResult w r dst len))
        (equalTemplate (w.times r) (testLeft w r dst len) (testRight w r dst len)
          (testResult w r dst len))))

theorem next_value (w r dst:Term h) (v:Fin h→ℕ):
    (nextT w r dst).eval v=dst.eval v+w.eval v*r.eval v:=by
  simp only [nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem tested (w r value modulus flag dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (large:1<n) (rlarge:1<r.eval v) (positive:0<w.eval v) (small:value.eval v<n)
    (rn:¬r.eval v∣n) (fitModulus:n<2^w.eval v)
    (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (fitExponent:n<2^len.eval v) (nf:modulus.eval v+w.eval v≤dst.eval v)
    (ff:flag.eval v+len.eval v≤dst.eval v)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (exponent:view m (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse):
    let out:=rows 0 m ((testProgram w r value modulus flag dst len).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out ((testResult w r dst len).eval v)=
        (by classical exact decide ((cyclicLinear n (r.eval v) (value.eval v))^n=
          (generator n (r.eval v))^n+(value.eval v:Cyclic n (r.eval v))):Bool):=by
  classical
  letI:NeZero n:=⟨by omega⟩
  letI:NeZero (r.eval v):=⟨by omega⟩
  let left:=rows 0 m ((literalPower w r value modulus flag dst len).rows v)
  let right:=rows 0 left ((literalPower w r (Term.constant 0) modulus flag (testRightSeed w r dst len) len).rows v)
  let target:=rows 0 right ((NativePublicWord.fill w value (testRight w r dst len) (testResult w r dst len)).rows v)
  have leftBound:=literal_result_later w r dst len v
  have seedValue:(testRightSeed w r dst len).eval v=(testLeft w r dst len).eval v+w.eval v*r.eval v:=
    next_value w r (testLeft w r dst len) v
  have rightBound:=literal_result_later w r (testRightSeed w r dst len) len v
  have resultValue:(testResult w r dst len).eval v=(testRight w r dst len).eval v+w.eval v*r.eval v:=
    next_value w r (testRight w r dst len) v
  change dst.eval v+w.eval v*r.eval v≤(testLeft w r dst len).eval v at leftBound
  change (testRightSeed w r dst len).eval v+w.eval v*r.eval v≤(testRight w r dst len).eval v at rightBound
  have l:=literal_powered w r value modulus flag dst len v m n large rlarge positive small
    fitModulus bounded fitExponent nf ff nn exponent
  change (∀i:ℕ,i<dst.eval v → left i=m i) ∧
    Rep (w.eval v) (r.eval v) left ((testLeft w r dst len).eval v)
      ((cyclicLinear n (r.eval v) (value.eval v))^n) at l
  have nnNow:view left (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m left (dst.eval v) _ _ l.1 nf).trans nn
  have expNow:view left (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse:=
    (below_view m left (dst.eval v) _ _ l.1 ff).trans exponent
  have rr:=literal_powered w r (Term.constant 0) modulus flag (testRightSeed w r dst len) len v left n
    large rlarge positive (by change 0<n;omega) fitModulus bounded fitExponent
    (by omega) (by omega) nnNow expNow
  simp only [Term.eval,cyclicLinear,Nat.cast_zero,add_zero] at rr
  have leftNow:=kept _ _ left right ((testRightSeed w r dst len).eval v) _
    ((cyclicLinear n (r.eval v) (value.eval v))^n) rr.1 (by rw [seedValue]) l.2
  have add_:=constant_added w r value (testRight w r dst len) v right n
    ((generator n (r.eval v))^n) positive small (generator_zero n _ n rn) rr.2
  change (∀i:ℕ,i<(testRight w r dst len).eval v → target i=right i) ∧
    Rep (w.eval v) (r.eval v) target ((testRight w r dst len).eval v)
      ((generator n (r.eval v))^n+(value.eval v:Cyclic n (r.eval v))) at add_
  have leftFinal:=kept _ _ right target ((testRight w r dst len).eval v) _
    ((cyclicLinear n (r.eval v) (value.eval v))^n) add_.1 (by omega) leftNow
  have comparison:=compared w r (testLeft w r dst len) (testRight w r dst len) (testResult w r dst len)
    v target n ((cyclicLinear n (r.eval v) (value.eval v))^n)
    ((generator n (r.eval v))^n+(value.eval v:Cyclic n (r.eval v)))
    fitModulus (by omega) (by rw [resultValue]) leftFinal add_.2
  simp only [testProgram,Family.rows,rows_append]
  exact ⟨fun i hi=>(comparison.2 i (by omega)).trans ((add_.1 i (by omega)).trans
    ((rr.1 i (by omega)).trans (l.1 i hi))),comparison.1⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.tested
