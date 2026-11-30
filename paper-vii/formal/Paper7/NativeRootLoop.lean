import Paper7.NativeRootRound

namespace Paper7.NativeRootMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def stride (w:Term h):Term h:=((Term.constant 6).times w).plus (.constant 7)
def position (w c i:Term h):Term h:=c.plus ((stride w).times i)
def body (w L k n c:Term h):Family (h+1):=
  round w.up k.up (L.up.minus ((Term.var (Fin.last h)).plus (.constant 1))) n.up
    (position w.up c.up (.var (Fin.last h)))
def steps (w L k n c:Term h) (v:Fin h→ℕ) (i:ℕ):List Row:=
  (List.range i).flatMap (fun j=>(body w L k n c).rows (extend v j))
def program (w L k n c:Term h):Family h:=.seq (zeroTemplate w c) (.each L (body w L k n c))

theorem position_value (w c i:Term h) (v:Fin h→ℕ):
    (position w c i).eval v=c.eval v+(6*w.eval v+7)*i.eval v:=by
  simp only [position,stride,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem iterated (w L k n c:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (width:L.eval v*L.eval v+1≤w.eval v) (degree:k.eval v≤L.eval v)
    (nf:n.eval v+w.eval v≤c.eval v) (nfit:N<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N [])
    (zero:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) 0 [])
    (i:ℕ) (within:i≤L.eval v):
    let out:=rows 0 m (steps w L k n c v i)
    (∀j:ℕ,j<c.eval v → out j=m j) ∧
      view out (c.eval v+(6*w.eval v+7)*i) (w.eval v)=
        BitStream.low (w.eval v) (NativeAKS.rootPrefix N (k.eval v) (L.eval v) i) []:=by
  induction i with
  | zero=>simpa only [steps,List.range_zero,List.flatMap_nil,rows,Nat.mul_zero,Nat.add_zero,NativeAKS.rootPrefix]
      using And.intro (fun (j:ℕ) (_:j<c.eval v)=>(rfl:m j=m j)) zero
  | succ i ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (steps w L k n c v i)
    have nnow:view now (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
      (below_view m now (c.eval v) _ _ previous.1 nf).trans nn
    have fit:(NativeAKS.rootPrefix N (k.eval v) (L.eval v) i+2^(L.eval v-(i+1)))^k.eval v<2^w.eval v:=
      (NativeAKS.bounded_power _ _ _ (NativeAKS.prefix_candidate N (k.eval v) (L.eval v) i (by omega)) degree).trans_le
        (Nat.pow_le_pow_right (by decide) width)
    have run_:=rounded w.up k.up (L.up.minus ((Term.var (Fin.last h)).plus (.constant 1))) n.up
      (position w.up c.up (.var (Fin.last h))) (extend v i) now
    repeat rw [Term.lifted] at run_
    simp only [position_value,Term.minus,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ N (NativeAKS.rootPrefix N (k.eval v) (L.eval v) i) (by omega) nfit fit nnow previous.2
    have dest:(resultAt w.up (position w.up c.up (.var (Fin.last h)))).eval (extend v i)=
        c.eval v+(6*w.eval v+7)*(i+1):=by
      rw [result_value,position_value]
      simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last]
      ring
    rw [dest] at hit
    have split:steps w L k n c v (i+1)=steps w L k n c v i++(body w L k n c).rows (extend v i):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    exact ⟨fun j hj=>(hit.1 j (by omega)).trans (previous.1 j hj),hit.2⟩

theorem computed (w L k n c:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (width:L.eval v*L.eval v+1≤w.eval v) (degree:k.eval v≤L.eval v)
    (nf:n.eval v+w.eval v≤c.eval v) (nfit:N<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w L k n c).rows v)
    (∀i:ℕ,i<c.eval v → out i=m i) ∧
      view out ((position w c L).eval v) (w.eval v)=
        BitStream.low (w.eval v) (NativeAKS.rootSearch N (k.eval v) (L.eval v) 0) []:=by
  let start:=rows 0 m (zeroRows (w.eval v) (c.eval v))
  have old:∀i:ℕ,i<c.eval v → start i=m i:=map_old _ _ _ _ _ m
  have nnow:view start (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m start (c.eval v) _ _ old nf).trans nn
  have run_:=iterated w L k n c v start N width degree nf nfit nnow
    (zero_value _ _ m) (L.eval v) le_rfl
  rw [NativeAKS.prefix_complete] at run_
  simp only [program,Family.rows,rows_append,zero_template,position_value]
  exact ⟨fun i hi=>(run_.1 i hi).trans (old i hi),run_.2⟩

end Paper7.NativeRootMachine
#print axioms Paper7.NativeRootMachine.computed
