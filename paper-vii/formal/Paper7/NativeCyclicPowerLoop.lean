import Paper7.NativeCyclicPowerRound
import Paper7.NativeBinaryPaddedCodec

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def posT (w r d j:Term h):Term h:=d.plus (((Term.constant 5).times (sizeT w r)).times j)
def powerBody (w r a modulus flag d:Term h):Family (h+1):=
  powerRound w.up r.up a.up modulus.up (flag.up.plus (.var (Fin.last h)))
    (posT w.up r.up d.up (.var (Fin.last h)))
def powerLoop (w r a modulus flag d len:Term h):Family h:=.each len (powerBody w r a modulus flag d)
def powerRows (w r a modulus flag d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(powerBody w r a modulus flag d).rows (extend v i))

theorem pos_value (w r d j:Term h) (v:Fin h→ℕ):
    (posT w r d j).eval v=d.eval v+5*(w.eval v*r.eval v)*j.eval v:=by
  simp only [posT,sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem power_iterated (w r a modulus flag d len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (af:a.eval v+w.eval v*r.eval v≤d.eval v)
    (nf:modulus.eval v+w.eval v≤d.eval v) (ff:flag.eval v+len.eval v≤d.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x) (unit:Rep (w.eval v) (r.eval v) m (d.eval v) (1:Cyclic n (r.eval v)))
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []) (j:ℕ) (within:j≤len.eval v):
    let out:=rows 0 m (powerRows w r a modulus flag d v j)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out (d.eval v+5*(w.eval v*r.eval v)*j)
        (x^NativeJetBinaryPower.number (fun i=>m (flag.eval v+i:ℕ)) j):=by
  induction j with
  | zero=>
    simp only [powerRows,List.range_zero,List.flatMap_nil,rows,Nat.mul_zero,Nat.add_zero,NativeJetBinaryPower.number,pow_zero]
    exact ⟨fun _ _=>trivial,unit⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (powerRows w r a modulus flag d v j)
    let p:=d.eval v+5*(w.eval v*r.eval v)*j
    have lower:d.eval v≤p:=Nat.le_add_right _ _
    have xnow:=kept _ _ m now (d.eval v) _ x previous.1 af xb
    have nnow:view now (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
      (below_view m now (d.eval v) _ _ previous.1 nf).trans nn
    have bit:now (flag.eval v+j:ℕ)=m (flag.eval v+j:ℕ):=previous.1 _ (by omega)
    have run_:=power_round w.up r.up a.up modulus.up (flag.up.plus (.var (Fin.last h)))
      (posT w.up r.up d.up (.var (Fin.last h))) (extend v j) now
    repeat rw [Term.lifted] at run_
    simp only [Term.plus,Term.eval,Bin.eval,pos_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ n x (x^NativeJetBinaryPower.number (fun i=>m (flag.eval v+i:ℕ)) j)
      fitModulus bounded (af.trans lower) (nf.trans lower) (by omega) xnow previous.2 nnow
    rw [bit,advance_power] at hit
    have dest:(resultT w.up r.up (posT w.up r.up d.up (.var (Fin.last h)))).eval (extend v j)=
        d.eval v+5*(w.eval v*r.eval v)*(j+1):=by
      rw [result_value,pos_value]
      simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last]
      ring
    rw [dest] at hit
    have split:powerRows w r a modulus flag d v (j+1)=powerRows w r a modulus flag d v j++
        (powerBody w r a modulus flag d).rows (extend v j):=by
      simp only [powerRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    exact ⟨fun i hi=>(hit.1 i (hi.trans_le lower)).trans (previous.1 i hi),hit.2⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.power_iterated
