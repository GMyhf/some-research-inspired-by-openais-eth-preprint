import Paper7.QuantumMatrixDay

/-! At every original date the actual bare-file scan stores, and
retains, all sixteen exact residue words for every wire's unfinished
numerator matrix. This includes wires untouched by the parsed gate. -/
namespace Paper7.QuantumMatrixPass
open QuantumGates QuantumFrontier QuantumNetwork QuantumCircuit QuantumCircuitFile QuantumGateWalk
open QuantumCyclotomic QuantumSegments QuantumMatrixBlocks QuantumMatrixHistory NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def limit (L:Term k):Term k:=baseT (W L) L (L.plus (.constant 1)) (.constant 0)
def L:Term 1:=.var 0
def fileProgram:Family 1:=bare day (limit L)
theorem bounds (gs:List (Gate n)) (x z:Basis n):n≤(write gs x z).length ∧ gs.length≤(write gs x z).length:=by
  rw [length_];have le_:=Nat.mul_le_mul_left gs.length (show 1≤4+2*n.size by omega);rw [Nat.mul_one] at le_;constructor <;>omega
theorem ideal_ (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let size:=bs.length;let v:=parameters size n n.size
    let m:=rows 0 (memory bs) ((List.range gs.length).flatMap (ideal day gs v))
    ∀p:Fin gs.length,∀u:Fin n,Holds (width size) (result size p.val u.val) m (matrix (gs.take (p.val+1)) u):=by
  let bs:=write gs x z;let size:=bs.length;let v:=parameters size n n.size;let m:=memory bs
  have fit:n≤size:=(bounds gs x z).1
  have inv (k:ℕ) (hk:k≤gs.length):
      let q:=rows 0 m ((List.range k).flatMap (ideal day gs v))
      ∀p<k,∀u:Fin n,Holds (width size) (result size p u.val) q (matrix (gs.take (p+1)) u):=by
    induction k with
    | zero=>intro p hp;omega
    | succ k ih=>
      have live:k<gs.length:=by omega
      let A:=matrix (gs.take k)
      let q:=rows 0 m ((List.range k).flatMap (ideal day gs v))
      have prev (u:Fin n) (pos:0<k):Holds (width size) (result size (k-1) u.val) q (A u):=by
        have r:=ih live.le (k-1) (by omega) u
        rwa [show k-1+1=k by omega] at r
      obtain ⟨saved,current⟩:=run_day size n.size k gs[k] q A fit (fun u eq=>by subst k;rfl) prev
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      rw [show ideal day gs v k=day.rows (regs v k gs[k]) from dif_pos live]
      intro p hp u;by_cases eq:p=k
      · subst p;rw [tick gs k live u];exact current u
      · have prior:p<k:=by omega
        exact below _ _ _ _ _ _ (ih live.le p prior u) saved (room (after _ _ _ _ _ prior (u.isLt.le.trans fit)))
  exact fun p u=>inv gs.length le_rfl p.val p.isLt u
theorem compiled (gs:List (Gate n)) (x z:Basis n) (p:Fin gs.length) (u:Fin n):
    let bs:=write gs x z;let size:=bs.length;let v:=fun _:Fin 1=>size;let m:=rows 0 (memory bs) (fileProgram.rows v)
    Holds (width size) (result size p.val u.val) m ((prepared (gs.take (p.val+1)) x).2.mat u):=by
  let size:=(write gs x z).length;let v:=fun _:Fin 1=>size
  obtain ⟨ns,gsz⟩:=bounds gs x z
  have out: (limit L).eval v=base size (size+1) 0:=by simp only [limit,baseT,Term.plus,Term.times_value,Term.eval,Bin.eval,W];rfl
  have room_:result size p.val u.val+16*width size≤(limit L).eval v:=by
    rw [out];apply room;exact after _ _ _ _ _ (p.isLt.trans_le gsz |>.trans (Nat.lt_succ_self _)) (u.isLt.le.trans ns)
  have same:=QuantumGateWalk.unwrapped day (limit L) gs x z (fun j m=>frozen size n.size j.val gs[j.val] m ns)
  rw [QuantumMatrixHistory.source]
  exact below _ _ _ _ _ _ (ideal_ gs x z p u) same room_
#print axioms compiled
end Paper7.QuantumMatrixPass
