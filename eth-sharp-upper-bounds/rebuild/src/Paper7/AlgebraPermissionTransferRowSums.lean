import Paper7.AlgebraPermissionTransferGramBatch

/-! Multiply every sample row by the stored Cramer cofactor vector.
Materialize its integer numerator modulo the working word in a fresh
contiguous array, retaining the denominator and input sample words. -/
namespace Paper7.PermissionTransferRowSums
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle

def contraction (n:ℕ) (x y:ℕ→ℤ):ℤ:=((List.range n).map (fun i=>x i*y i)).sum

theorem cast_ (w n:ℕ) (x y:ℕ→ℤ):((List.range n).map (fun i=>(x i:Word w)*(y i:Word w))).sum=(contraction n x y:Word w):=by
  simp only [contraction,Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul]

def code_ (w r c a z one d:ℕ):List Row:=let tmp:=d+w*r
  (List.range r).flatMap (fun i=>PermissionTransferDot.code_ w c (fun j=>addr w a c i j) (fun j=>z+w*j) one (d+w*i) tmp)
def emit (w r c a z one d:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u);let j:Term (u+2):=.var (Fin.last (u+1))
  .each r (PermissionTransferDot.emit w.up c.up (PermissionGaussianSchurTable.atT w.up.up a.up.up c.up.up i.up j)
    (z.up.up.plus (w.up.up.times j)) one.up (d.up.plus (w.up.times i)) ((d.plus (w.times r)).up))

theorem printed (w r c a z one d:Term u) (p:Fin u→ℕ):
    (emit w r c a z one d).rows p=code_ (w.eval p) (r.eval p) (c.eval p) (a.eval p) (z.eval p) (one.eval p) (d.eval p):=by
  simp only [emit,Family.rows,PermissionTransferDot.printed,PermissionGaussianSchurTable.atT,Term.plus,Term.times_value,
    Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,code_,addr]

theorem value (w r c a z one d:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→ℤ) (Z:ℕ→ℤ)
    (ar:a+w*(r*c)≤d) (zr:z+w*c≤d) (u:one+w≤d)
    (raw:holds w a r c m (fun i k=>(A i k:Word w)))
    (vec:∀ i < c,view m (z+w*i) w=encode w (Z i:Word w)) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w r c a z one d)
    (∀i:ℕ,i<d → R i=m i) ∧ ∀ i < r,view R (d+w*i) w=encode w (contraction c (A i) Z:Word w):=by
  let tmp:=d+w*r
  have tt:d≤tmp:=Nat.le_add_right ..
  apply PermissionWordOutputs.scan
  intro i hi x old
  have af (j:ℕ) (hj:j<c):addr w a c i j+w≤d:=(bounded hi hj w a).trans ar
  have zf (j:ℕ) (hj:j<c):z+w*j+w≤d:=(PermissionJetProductCell.after w z j c hj).trans zr
  have h:=PermissionTransferDot.value w c (fun j=>addr w a c i j) (fun j=>z+w*j) one (d+w*i) tmp x
    (fun j=>(A i j:Word w)) (fun j=>(Z j:Word w)) (fun j hj=>(af j hj).trans tt) (fun j hj=>(zf j hj).trans tt)
    (u.trans tt) (PermissionJetProductCell.after w d i r hi)
    (fun j hj=>(below_view m x d _ w old (af j hj)).trans (raw i j hi hj))
    (fun j hj=>(below_view m x d _ w old (zf j hj)).trans (vec j hj)) ((below_view m x d one w old u).trans unit_)
  exact ⟨h.1,h.2.trans (congrArg (encode w) (cast_ w c (A i) Z))⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferRowSums
