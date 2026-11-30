import Paper7.AlgebraPermissionTransferGramDet

/-! All c replacements and the original Gram determinant run in one
public loop. They reuse a single matrix window and store each signed
word in its own surviving output slot. -/
namespace Paper7.PermissionTransferGramBatch
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRectangle PermissionGaussianCapacity

def code_ (r c b a v one d:ℕ):List Row:=let w:=precision c b+1;let tmp:=d+w*(c+1)
  (List.range (c+1)).flatMap (fun i=>PermissionTransferGramDet.code_ r c b a v one (d+w*i) tmp i)
def emit (r c b a v one d:Term u):Family u:=let w:=(PermissionGaussianMachine.precT c b).plus (.constant 1)
  let n:=c.plus (.constant 1);let tmp:=d.plus (w.times n);let i:Term (u+1):=.var (Fin.last u)
  .each n (PermissionTransferGramDet.emit r.up c.up b.up a.up v.up one.up (d.up.plus (w.up.times i)) tmp.up i)

theorem printed (r c b a v one d:Term u) (p:Fin u→ℕ):
    (emit r c b a v one d).rows p=code_ (r.eval p) (c.eval p) (b.eval p) (a.eval p) (v.eval p) (one.eval p) (d.eval p):=by
  simp only [emit,Family.rows,PermissionTransferGramDet.printed,PermissionGaussianMachine.precT,Term.plus,Term.times_value,
    Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,code_,precision,work,PermissionGaussianPhysicalCells.bits]

theorem value (r c b a v one d:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ)
    (height:∀j:Fin (c+1),Height (PermissionTransferGramDet.matrix r c j A V) b) (ar:a+(precision c b+1)*(r*c)≤d)
    (vr:v+(precision c b+1)*c≤d) (u:one+(precision c b+1)≤d)
    (raw:holds (precision c b+1) a r c m (fun i k=>(A i k:Word (precision c b+1))))
    (vec:∀ i < c,view m (v+(precision c b+1)*i) (precision c b+1)=encode (precision c b+1) (V i:Word (precision c b+1)))
    (unit_:view m one (precision c b+1)=encode (precision c b+1) (1:Word (precision c b+1))):
    let w:=precision c b+1;let R:=rows 0 m (code_ r c b a v one d)
    (∀i:ℕ,i<d → R i=m i) ∧ ∀j:Fin (c+1),view R (d+w*j.val) w=encode w ((PermissionTransferGramDet.matrix r c j A V).det:Word w):=by
  let w:=precision c b+1;let tmp:=d+w*(c+1)
  have ds:d≤tmp:=Nat.le_add_right ..
  obtain ⟨save,answers⟩:=PermissionWordOutputs.scan w d (c+1) m
    (fun i=>PermissionTransferGramDet.code_ r c b a v one (d+w*i) tmp i)
    (fun j=>((PermissionTransferGramDet.matrix r c j A V).det:Word w)) (by
      intro i hi x old
      have a':=PermissionGaussianRectangle.keep ar _ m x old raw
      have v' (j:ℕ) (hj:j<c):view x (v+w*j) w=encode w (V j:Word w):=
        (below_view m x d _ w old ((PermissionJetProductCell.after w v j c hj).trans vr)).trans (vec j hj)
      exact PermissionTransferGramDet.value r c b a v one (d+w*i) tmp i x A V (height ⟨i,hi⟩)
        (ar.trans ds) (vr.trans ds) (u.trans ds) (PermissionJetProductCell.after w d i (c+1) hi) a' v'
        ((below_view m x d one w old u).trans unit_))
  exact ⟨save,fun j=>answers j j.isLt⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferGramBatch
