import Paper7.NativeCyclicSelect

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def sizeT (w r:Term h):Term h:=w.times r
def nextT (w r d:Term h):Term h:=d.plus (sizeT w r)
def squareT (w r d:Term h):Term h:=nextT w r d
def multiplyT (w r d:Term h):Term h:=nextT w r (squareT w r d)
def selectT (w r d:Term h):Term h:=nextT w r (multiplyT w r d)
def resultT (w r d:Term h):Term h:=(selectT w r d).plus ((Term.constant 2).times (sizeT w r))
def powerRound (w r a modulus flag d:Term h):Family h:=
  .seq (product w r d d modulus (squareT w r d))
    (.seq (product w r (squareT w r d) a modulus (multiplyT w r d))
      (muxTemplate (sizeT w r) (multiplyT w r d) (squareT w r d) flag (selectT w r d)))

def advance {R:Type*} [Mul R] (x b:R) (bit:Bool):R:=if bit then (b*b)*x else b*b

theorem advance_power {R:Type*} [Monoid R] (x:R) (k:ℕ) (b:Bool):
    advance x (x^k) b=x^(2*k+if b then 1 else 0):=by
  cases b <;> simp [advance,two_mul,pow_add]

theorem result_value (w r d:Term h) (v:Fin h→ℕ):
    (resultT w r d).eval v=d.eval v+5*(w.eval v*r.eval v):=by
  simp only [resultT,selectT,multiplyT,squareT,nextT,sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval]
  omega

theorem power_round (w r a modulus flag d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x b:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (af:a.eval v+w.eval v*r.eval v≤d.eval v)
    (nf:modulus.eval v+w.eval v≤d.eval v) (ff:flag.eval v<d.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x) (bb:Rep (w.eval v) (r.eval v) m (d.eval v) b)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((powerRound w r a modulus flag d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out ((resultT w r d).eval v) (advance x b (m (flag.eval v))):=by
  let S:=w.eval v*r.eval v
  have pv:(squareT w r d).eval v=d.eval v+S:=by simp only [squareT,nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  have qv:(multiplyT w r d).eval v=(squareT w r d).eval v+S:=by simp only [multiplyT,nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  have sv:(selectT w r d).eval v=(multiplyT w r d).eval v+S:=by simp only [selectT,nextT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  have ov:(resultT w r d).eval v=(selectT w r d).eval v+2*S:=by simp only [resultT,sizeT,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  let first:=rows 0 m ((product w r d d modulus (squareT w r d)).rows v)
  let second:=rows 0 first ((product w r (squareT w r d) a modulus (multiplyT w r d)).rows v)
  have sq:=multiplied w r d d modulus (squareT w r d) v m n b b fitModulus bounded
    (by rw [pv]) (by rw [pv]) (by omega) bb bb nn
  have xnow:=kept _ _ m first ((squareT w r d).eval v) _ x sq.1 (by omega) xb
  have nnow:view first (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m first ((squareT w r d).eval v) _ _ sq.1 (by omega)).trans nn
  have mul:=multiplied w r (squareT w r d) a modulus (multiplyT w r d) v first n (b*b) x fitModulus bounded
    (by rw [qv]) (by omega) (by omega) sq.2 xnow nnow
  have sqnow:=kept _ _ first second ((multiplyT w r d).eval v) _ (b*b) mul.1 (by rw [qv]) sq.2
  have flag_:second (flag.eval v)=m (flag.eval v):=
    (mul.1 _ (by omega)).trans (sq.1 _ (by omega))
  have choice:=selected (w.eval v) (r.eval v) ((multiplyT w r d).eval v) ((squareT w r d).eval v)
    (flag.eval v) ((selectT w r d).eval v) second ((b*b)*x) (b*b)
    (by rw [sv]) (by omega) (by omega) mul.2 sqnow
  rw [flag_] at choice
  simp only [powerRound,Family.rows,rows_append,mux_template,Term.times_value,sizeT]
  rw [ov]
  exact ⟨fun i hi=>(choice.1 i (by omega)).trans ((mul.1 i (by omega)).trans (sq.1 i (by omega))),choice.2⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.power_round
