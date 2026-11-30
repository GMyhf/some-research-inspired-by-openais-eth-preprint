import Paper7.AlgebraPermissionTransferFourRows

/-! Emit a complete fixed four-entry transfer matrix, including each
negative entry, from the single physically stored unit. -/
namespace Paper7.PermissionTransferFourConst
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferCompute PermissionTransferFourRows

def code_ (x:Four) (w one d:ℕ):List Row:=schedule 2 2 (fun i j=>PermissionTransferLiteral.code_ (at_ x i j)
  w one (addr w d 2 i j) (d+w*4))
def cellT (x:Four) (w one d i j:Term u):Family u:=let zero:Term u:=.constant 0
  let dst:=PermissionGaussianSchurTable.atT w d (.constant 2) i j;let s:=d.plus (w.times (.constant 4))
  let put (z:ℤ):=PermissionTransferLiteral.emit z w one dst s
  .branch i zero (.branch j zero (put x.a) (put x.b)) (.branch j zero (put x.c) (put x.d))
def emit (x:Four) (w one d:Term u):Family u:=.each (.constant 2) (.each (.constant 2)
  (cellT x w.up.up one.up.up d.up.up (.var (Fin.last u).castSucc) (.var (Fin.last (u+1)))))

theorem row_ (x:Four) (w one d i j:Term u) (p:Fin u→ℕ):
    (cellT x w one d i j).rows p=PermissionTransferLiteral.code_ (at_ x (i.eval p) (j.eval p)) (w.eval p) (one.eval p)
    (addr (w.eval p) (d.eval p) 2 (i.eval p) (j.eval p)) (d.eval p+w.eval p*4):=by
  simp only [cellT,Family.rows,PermissionTransferLiteral.printed,PermissionGaussianSchurTable.atT,Term.plus,
    Term.times_value,Term.eval,Bin.eval,addr,at_]
  split <;> split <;> rfl

theorem printed (x:Four) (w one d:Term u) (p:Fin u→ℕ):(emit x w one d).rows p=code_ x (w.eval p) (one.eval p) (d.eval p):=by
  simp only [emit,Family.rows,row_,Term.lifted,Term.eval,extend,Fin.lastCases_last,Fin.lastCases_castSucc,code_,schedule]

theorem value (x:Four) (w one d:ℕ) (m:ℤ→Bool) (ofit:one+w≤d) (old:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ x w one d)
    (∀j:ℕ,j<d → R j=m j) ∧ Holds w d R x:=by
  apply PermissionGaussianRectangle.scan
  intro i j hi hj b keep
  exact PermissionTransferLiteral.value (at_ x i j) w one (addr w d 2 i j) (d+w*4) b
    ((below_view m b d one w keep ofit).trans old) (ofit.trans (Nat.le_add_right ..)) (bounded hi hj w d)

#print axioms printed
#print axioms value
end Paper7.PermissionTransferFourConst
