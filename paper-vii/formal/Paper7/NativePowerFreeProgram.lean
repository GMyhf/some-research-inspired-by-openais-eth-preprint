import Paper7.NativePowerFreeLoop

namespace Paper7.NativePowerFreeMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem conditions (N L:ℕ) (large:1<N) (size:N<2^L):
    (∀i<L-2,(NativeAKS.rootSearch N (i+2) L 0)^(i+2)≠N) ↔ NativeAKS.PowerFree N:=by
  rw [NativeAKS.powerFree_iff_bounded_roots N L large size]
  constructor
  · intro tests k lo hi
    have h:=tests (k-2) (by omega)
    simpa only [Nat.sub_add_cancel lo] using h
  · intro tests i hi
    exact tests (i+2) (by omega) (by omega)

theorem computed (w L n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (large:1<N) (size:N<2^L.eval v) (width:L.eval v*L.eval v+1≤w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v) (nfit:N<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w L n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=(by classical exact decide (NativeAKS.PowerFree N):Bool):=by
  let start:=writeRow 0 m (gate 0 0 (dst.eval v) (fun _ _=>true))
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
  have initial:start (dst.eval v)=true:=by simp only [start,gate_value,if_true]
  have nnow:view start (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m start (dst.eval v) _ _ old nf).trans nn
  have run_:=iterated w L n dst v start N width nf nfit nnow initial (L.eval v-2) le_rfl
  simp only [program,Family.rows,gateTemplate,Term.eval,rows_append,rows,count,Term.minus,Bin.eval]
  refine ⟨fun i hi=>(run_.1 i hi).trans (old i hi),?_⟩
  apply run_.2.trans
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact conditions N (L.eval v) large size

end Paper7.NativePowerFreeMachine
#print axioms Paper7.NativePowerFreeMachine.computed
