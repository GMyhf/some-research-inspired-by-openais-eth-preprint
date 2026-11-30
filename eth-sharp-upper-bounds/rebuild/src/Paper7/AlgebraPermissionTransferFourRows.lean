import Paper7.AlgebraPermissionTransferLiteral
import Paper7.AlgebraPermissionTransferCompute

/-! A four-coordinate integer transfer record occupies four actual
word windows. Matrix multiplication computes and saves all four dot
products with the two original coordinates in each contraction. -/
namespace Paper7.PermissionTransferFourRows
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferCompute

def at_ (x:Four) (i j:ℕ):ℤ:=if i=0 then (if j=0 then x.a else x.b) else (if j=0 then x.c else x.d)
abbrev Holds (w a:ℕ) (m:ℤ→Bool) (x:Four):Prop:=holds w a 2 2 m (fun i j=>(at_ x i j:Word w))
def cell (w a b one d i j:ℕ):List Row:=PermissionTransferDot.code_ w 2 (fun k=>addr w a 2 i k) (fun k=>addr w b 2 k j)
  one (addr w d 2 i j) (d+w*(2*2))
def code_ (w a b one d:ℕ):List Row:=schedule 2 2 (cell w a b one d)
def cellT (w a b one d i j:Term u):Family u:=let two:Term u:=.constant 2;let k:Term (u+1):=.var (Fin.last u)
  PermissionTransferDot.emit w two (PermissionGaussianSchurTable.atT w.up a.up two.up i.up k)
    (PermissionGaussianSchurTable.atT w.up b.up two.up k j.up) one (PermissionGaussianSchurTable.atT w d two i j)
    (d.plus (w.times (.constant 4)))
def emit (w a b one d:Term u):Family u:=.each (.constant 2) (.each (.constant 2) (cellT w.up.up a.up.up b.up.up
  one.up.up d.up.up (.var (Fin.last u).castSucc) (.var (Fin.last (u+1)))))

theorem printed (w a b one d:Term u) (p:Fin u→ℕ):
    (emit w a b one d).rows p=code_ (w.eval p) (a.eval p) (b.eval p) (one.eval p) (d.eval p):=by
  simp only [emit,Family.rows,cellT,PermissionTransferDot.printed,PermissionGaussianSchurTable.atT,
    Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,Fin.lastCases_castSucc,
    code_,schedule]
  rfl

theorem pair (w:ℕ) (x y:Four) (i j:ℕ) (hi:i<2) (hj:j<2):
    ((List.range 2).map (fun k=>(at_ x i k:Word w)*(at_ y k j:Word w))).sum=(at_ (mul x y) i j:Word w):=by
  interval_cases i <;> interval_cases j <;> simp [List.range_succ,at_,mul]

theorem value (w a b one d:ℕ) (m:ℤ→Bool) (x y:Four) (fitA:a+w*4≤d) (fitB:b+w*4≤d) (unitFit:one+w≤d)
    (X:Holds w a m x) (Y:Holds w b m y) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w a b one d)
    (∀i:ℕ,i<d → R i=m i) ∧ Holds w d R (mul x y):=by
  apply PermissionGaussianRectangle.scan
  intro i j hi hj t old
  let s:=d+w*4;have ds:d≤s:=Nat.le_add_right ..
  have fa (k:ℕ) (hk:k<2):addr w a 2 i k+w≤d:=(bounded hi hk w a).trans fitA
  have fb (k:ℕ) (hk:k<2):addr w b 2 k j+w≤d:=(bounded hk hj w b).trans fitB
  have dot_:=PermissionTransferDot.value w 2 (fun k=>addr w a 2 i k) (fun k=>addr w b 2 k j) one (addr w d 2 i j) s t
    (fun k=>(at_ x i k:Word w)) (fun k=>(at_ y k j:Word w)) (fun k hk=>(fa k hk).trans ds) (fun k hk=>(fb k hk).trans ds)
    (unitFit.trans ds) (bounded hi hj w d)
    (fun k hk=>(below_view m t d _ w old (fa k hk)).trans (X i k hi hk))
    (fun k hk=>(below_view m t d _ w old (fb k hk)).trans (Y k j hk hj))
    ((below_view m t d one w old unitFit).trans unit_)
  exact ⟨dot_.1,dot_.2.trans (congrArg (encode w) (pair w x y i j hi hj))⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferFourRows
