import Paper7.DNNFOriginalPublicMarkValues

/-! The flattened grid at one time contains the true bottom-up SAT bit
and every context bit. Every predecessor read lands in an earlier gate
row, even when a target equals the current gate or the gate is nullary. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan

theorem mark_step {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i h : Term d) (t : Fin g) (col : ℕ) (iv:i.eval v=t.val) (hv:h.eval v=col) (fit:col<g+1)
    (earlier:∀u : Fin t.val,∀c<g+1,mem (markAddr ((endGates p).eval v) g u.val c)=markValue D u.val c):
    (markBody p i h).Yields v mem (markAddr ((endGates p).eval v) g t.val col) (markValue D t.val col):=by
  let b:=endGates p
  let S:=stride p
  let dst:=markAddr (b.eval v) g t.val col
  have room:b.eval v≤dst:=by dsimp [dst,markAddr];omega
  have prior (offset : Term d) (c : ℕ) (cv:offset.eval v=c) (size:c<g+1):
      Previous v (b.plus offset) S mem dst (fun u : Fin t.val=>markValue D u.val c):=by
    intro u
    have st:S.eval v=g+1:=stride_value B
    have loc:(b.plus offset).eval v+u.val*S.eval v=b.eval v+c+u.val*(g+1):=by
      change b.eval v+offset.eval v+u.val*S.eval v=_;rw [st,cv]
    rw [loc]
    refine ⟨mark_earlier _ _ _ _ _ _ size,?_⟩
    rw [show b.eval v+c+u.val*(g+1)=markAddr (b.eval v) g u.val c by unfold markAddr;omega]
    exact earlier u c size
  have ps:Previous v b S mem dst (fun u : Fin t.val=>(satisfiable D).flags[(down t u).val]):=by
    intro j;have at_:=prior (.constant 0) 0 rfl (Nat.zero_lt_succ g) j
    change b.eval v+0+j.val*S.eval v<dst ∧ mem (b.eval v+0+j.val*S.eval v:ℕ)=markValue D j.val 0 at at_
    rw [Nat.add_zero] at at_;exact ⟨at_.1,at_.2.trans (sat_value D (down t j))⟩
  apply branch_yields
  · intro zero
    have z:col=0:=hv.symm.trans zero
    rw [show markValue D t.val col=(satisfiable D).flags[t.val] by rw [z,sat_value]]
    have reached:=sat_cell B i b S t iv dst room _ ps
    have conclude:=scan_closed (satStep D) t
    exact ⟨reached.1,reached.2.trans conclude⟩
  · intro ne
    have nz:col≠0:=fun z=>ne (hv.trans z)
    let u:Fin g:=⟨col-1,by omega⟩
    have succ:u.val+1=col:=by dsimp [u];omega
    let Y:=reaches D (satisfiable D).flags u
    have pr:Previous v (b.plus h) S mem dst (fun j : Fin t.val=>Y.flags[(down t j).val]):=by
      intro j;obtain ⟨safe,data⟩:=prior h col hv fit j
      refine ⟨safe,data.trans ?_⟩
      exact succ ▸ context_value D (down t j) u
    have tv:(h.minus (.constant 1)).eval v=u.val:=by change h.eval v-1=_;rw [hv]
    have reached:=reach_cell B i (h.minus (.constant 1)) b (b.plus h) S t u iv tv dst room (satisfiable D).flags _ ps pr
    have conclude:=scan_closed (reachesStep D (satisfiable D).flags u) t
    rw [show markValue D t.val col=Y.flags[t.val] from succ ▸ context_value D t u]
    exact ⟨reached.1,reached.2.trans conclude⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.mark_step
