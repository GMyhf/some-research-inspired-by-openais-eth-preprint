import Paper7.AlgebraPermissionTransferFourRows

/-! Repeat the actual two-by-two multiply block a public unary number
of times. All earlier partial products and the true stationary factor
remain valid while the accumulator advances along the same tape. -/
namespace Paper7.PermissionTransferFourPower
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferCompute PermissionTransferFourRows

def atSlot (w a n:ℕ):=a+(w*4)*n
def slotT (w a n:Term u):=a.plus ((w.times (.constant 4)).times n)
def code_ (w a b one n:ℕ):List Row:=(List.range n).flatMap (fun i=>PermissionTransferFourRows.code_ w (atSlot w a i) b one (atSlot w a (i+1)))
def emit (w a b one n:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u)
  .each n (PermissionTransferFourRows.emit w.up (slotT w.up a.up i) b.up one.up (slotT w.up a.up (i.plus (.constant 1))))

theorem printed (w a b one n:Term u) (p:Fin u→ℕ):
    (emit w a b one n).rows p=code_ (w.eval p) (a.eval p) (b.eval p) (one.eval p) (n.eval p):=by
  simp only [emit,Family.rows,PermissionTransferFourRows.printed,slotT,Term.lifted,Term.plus,Term.times_value,
    Term.eval,Bin.eval,extend,Fin.lastCases_last,code_,atSlot]

def power (v f:Four):ℕ→Four
  | 0=>v
  | n+1=>mul (power v f n) f

theorem next_ (w a n:ℕ):atSlot w a n+w*4=atSlot w a (n+1):=by unfold atSlot;ring

theorem value (w a b one n:ℕ) (m:ℤ→Bool) (v f:Four) (fit:b+w*4≤a) (u:one+w≤a)
    (src:Holds w a m v) (factor:Holds w b m f) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w a b one n)
    (∀j:ℕ,j<a+w*4 → R j=m j) ∧ Holds w (atSlot w a n) R (power v f n):=by
  induction n with
  | zero=>
    simp only [code_,List.range_zero,List.flatMap_nil,rows,atSlot,Nat.mul_zero,Nat.add_zero,power]
    exact ⟨fun _ _=>True.intro,src⟩
  | succ n ih=>
    let old:=rows 0 m (code_ w a b one n);let pos:=atSlot w a n;let dst:=atSlot w a (n+1)
    have step:pos+w*4=dst:=next_ ..
    have room:a≤pos:=Nat.le_add_right ..
    have first:a≤a+w*4:=Nat.le_add_right ..
    have prev (j:ℕ) (hj:j<a+w*4):old j=m j:=ih.1 j hj
    have f':Holds w b old f:=PermissionGaussianRectangle.keep (fit.trans first) _ _ _ prev factor
    have unit':view old one w=encode w (1:Word w):=(below_view m old (a+w*4) one w prev (u.trans first)).trans unit_
    obtain ⟨saved,val⟩:=PermissionTransferFourRows.value w pos b one dst old (power v f n) f step.le
      (by omega) (by omega) ih.2 f' unit'
    have seq:code_ w a b one (n+1)=code_ w a b one n++PermissionTransferFourRows.code_ w pos b one dst:=by
      simp [code_,List.range_succ,pos,dst]
    rw [seq,rows_append]
    exact ⟨fun j hj=>(saved _ (by change j<a+w*4 at hj;omega)).trans (prev j hj),val⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferFourPower
