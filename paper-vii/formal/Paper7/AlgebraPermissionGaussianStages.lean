import Paper7.AlgebraPermissionGaussianStage

/-! Enumerate all decreasing dimensions in one public Family loop.
The tape offsets advance by the same original-capacity stride even
when a column is singular. -/
namespace Paper7.PermissionGaussianStages
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionGaussianOffsets

def code_ (k N one:ℕ):(n s:ℕ)→List Row
  | 0,_=>[]
  | n+1,s=>PermissionGaussianStage.code_ k N n s one++code_ k N one n (s+stride (k+1) N)
def close (w N n s:ℕ):=s+n*stride w N

theorem next_ (w N n s:ℕ):close w N n (s+stride w N)=close w N (n+1) s:=by
  unfold close;rw [Nat.succ_mul];omega

theorem flat_ (k N one n s:ℕ):
    (List.range n).flatMap (fun i=>PermissionGaussianStage.code_ k N (n-(i+1)) (s+i*stride (k+1) N) one)=
      code_ k N one n s:=by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,code_]
    simp only [Nat.zero_add,Nat.add_sub_cancel,Nat.zero_mul,Nat.add_zero]
    congr 1;rw [←ih (s+stride (k+1) N)]
    apply List.flatMap_congr;intro i _
    simp only [Nat.succ_mul];congr 1 <;> omega

def emit (k N one n s:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u)
  .each n (PermissionGaussianStage.emit k.up N.up (n.up.minus (i.plus (.constant 1)))
    (s.up.plus (i.times ((strideT (k.plus (.constant 1)) N).up))) one.up)

theorem printed (k N one n s:Term u) (v:Fin u→ℕ):(emit k N one n s).rows v=
    code_ (k.eval v) (N.eval v) (one.eval v) (n.eval v) (s.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianStage.printed,Term.minus,Term.plus,Term.times_value,Term.eval,
    Bin.eval,Term.lifted,stride_eval,extend,Fin.lastCases_last]
  exact flat_ ..

#print axioms flat_
#print axioms printed
end Paper7.PermissionGaussianStages
