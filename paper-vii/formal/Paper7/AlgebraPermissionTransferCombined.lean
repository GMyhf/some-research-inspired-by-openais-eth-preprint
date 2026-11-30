import Paper7.AlgebraPermissionTransferRowSums

/-! One ordinary printable sequence computes the common denominator,
every cofactor and public sample numerator, the weighted reply sum,
and a final true exact signed division on the same RAM. -/
set_option maxHeartbeats 2000000
namespace Paper7.PermissionTransferCombined
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRectangle PermissionGaussianCapacity PermissionTransferRowSums

def cof (r c j:ℕ) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ):ℤ:=(PermissionTransferGramDet.matrix r c j A V).det
def numer (r c:ℕ) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ) (i:ℕ):ℤ:=contraction c (A i) (fun j=>cof r c j A V)
def sum_ (r c:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ):ℤ:=contraction r (numer r c A V) Y

def bank (w c d:ℕ):=d+w*(c+1)
def total (w r c d:ℕ):=bank w c d+w*r
def answer (r c b d:ℕ):=let k:=precision c b;PermissionGaussianWordDivide.result k (total (k+1) r c d+(k+1))
def code_ (r c b a v y one d:ℕ):List Row:=let k:=precision c b;let w:=k+1;let e:=bank w c d;let z:=total w r c d
  PermissionTransferGramBatch.code_ r c b a v one d++PermissionTransferRowSums.code_ w r c a d one e++
    PermissionTransferDot.code_ w r (fun i=>e+w*i) (fun i=>y+w*i) one z (z+w)++
    PermissionGaussianWordDivide.code_ k z (d+w*c) (z+w)

def emit (r c b a v y one d:Term u):Family u:=let k:=PermissionGaussianMachine.precT c b;let w:=k.plus (.constant 1)
  let e:=d.plus (w.times (c.plus (.constant 1)));let z:=e.plus (w.times r);let tmp:=z.plus w
  let i:Term (u+1):=.var (Fin.last u)
  .seq (.seq (.seq (PermissionTransferGramBatch.emit r c b a v one d) (PermissionTransferRowSums.emit w r c a d one e))
    (PermissionTransferDot.emit w r (e.up.plus (w.up.times i)) (y.up.plus (w.up.times i)) one z tmp))
    (PermissionGaussianWordDivide.emit k z (d.plus (w.times c)) tmp)

theorem printed (r c b a v y one d:Term u) (p:Fin u→ℕ):
    (emit r c b a v y one d).rows p=code_ (r.eval p) (c.eval p) (b.eval p) (a.eval p) (v.eval p) (y.eval p) (one.eval p) (d.eval p):=by
  simp only [emit,Family.rows,PermissionTransferGramBatch.printed,PermissionTransferRowSums.printed,PermissionTransferDot.printed,
    PermissionGaussianWordDivide.printed,PermissionGaussianMachine.precT,Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,extend,
    Fin.lastCases_last,code_,bank,total,precision,work,PermissionGaussianPhysicalCells.bits]

theorem value (r c b a v y one d:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ)
    (height:∀j:Fin (c+1),Height (PermissionTransferGramDet.matrix r c j A V) b)
    (ar:a+(precision c b+1)*(r*c)≤d) (vr:v+(precision c b+1)*c≤d) (yr:y+(precision c b+1)*r≤d) (u:one+(precision c b+1)≤d)
    (raw:holds (precision c b+1) a r c m (fun i k=>(A i k:Word (precision c b+1))))
    (vec:∀ i < c,view m (v+(precision c b+1)*i) (precision c b+1)=encode (precision c b+1) (V i:Word (precision c b+1)))
    (replies:∀ i < r,view m (y+(precision c b+1)*i) (precision c b+1)=encode (precision c b+1) (Y i:Word (precision c b+1)))
    (unit_:view m one (precision c b+1)=encode (precision c b+1) (1:Word (precision c b+1)))
    (nz:cof r c c A V≠0) (div:cof r c c A V∣sum_ r c A V Y) (nzSize:(cof r c c A V).natAbs<2^precision c b)
    (sumSize:(sum_ r c A V Y).natAbs<2^precision c b):
    let w:=precision c b+1;let R:=rows 0 m (code_ r c b a v y one d)
    view R (answer r c b d) w=encode w ((sum_ r c A V Y/cof r c c A V:ℤ):Word w):=by
  let k:=precision c b;let w:=k+1;let e:=bank w c d;let z:=total w r c d
  let p:=rows 0 m (PermissionTransferGramBatch.code_ r c b a v one d)
  let q:=rows 0 p (PermissionTransferRowSums.code_ w r c a d one e)
  let t:=rows 0 q (PermissionTransferDot.code_ w r (fun i=>e+w*i) (fun i=>y+w*i) one z (z+w))
  have de:d≤e:=Nat.le_add_right ..
  have ez:e≤z:=Nat.le_add_right ..
  have edge:d+w*c+w=e:=by unfold e bank;rw [Nat.mul_succ];omega
  obtain ⟨pold,cs⟩:=PermissionTransferGramBatch.value r c b a v one d m A V height ar vr u raw vec unit_
  have coff (i:ℕ) (hi:i<c+1):view p (d+w*i) w=encode w (cof r c i A V:Word w):=cs ⟨i,hi⟩
  have raw':=PermissionGaussianRectangle.keep ar _ m p pold raw
  have unitP:view p one w=encode w (1:Word w):=(below_view m p d one w pold u).trans unit_
  obtain ⟨qold,ns⟩:=PermissionTransferRowSums.value w r c a d one e p A (fun j=>cof r c j A V)
    (ar.trans de) (by omega) (u.trans de) raw' (fun i hi=>coff i (by omega)) unitP
  have keep (i:ℕ) (hi:i<d):q i=m i:=(qold i (hi.trans_le de)).trans (pold i hi)
  have yf (i:ℕ) (hi:i<r):y+w*i+w≤z:=((PermissionJetProductCell.after w y i r hi).trans yr).trans (de.trans ez)
  have nf (i:ℕ) (hi:i<r):e+w*i+w≤z:=PermissionJetProductCell.after w e i r hi
  have source (i:ℕ) (hi:i<r):view q (y+w*i) w=encode w (Y i:Word w):=
    (below_view m q d _ w keep ((PermissionJetProductCell.after w y i r hi).trans yr)).trans (replies i hi)
  have unitQ:view q one w=encode w (1:Word w):=(below_view m q d one w keep u).trans unit_
  have zplus:z≤z+w:=Nat.le_add_right ..
  obtain ⟨told,sv⟩:=PermissionTransferDot.value w r (fun i=>e+w*i) (fun i=>y+w*i) one z (z+w) q
    (fun i=>(numer r c A V i:Word w)) (fun i=>(Y i:Word w)) (fun i hi=>(nf i hi).trans zplus) (fun i hi=>(yf i hi).trans zplus)
    (((u.trans de).trans ez).trans zplus) le_rfl ns source unitQ
  have sumWord:view t z w=encode w (sum_ r c A V Y:Word w):=sv.trans (congrArg (encode w) (cast_ w r (numer r c A V) Y))
  have denP:view p (d+w*c) w=encode w (cof r c c A V:Word w):=coff c (Nat.lt_succ_self _)
  have denQ: view q (d+w*c) w=encode w (cof r c c A V:Word w):=(below_view p q e _ w qold edge.le).trans denP
  have denT:view t (d+w*c) w=encode w (cof r c c A V:Word w):=(below_view q t z _ w told (edge.le.trans ez)).trans denQ
  simp only [code_,rows_append]
  exact (PermissionGaussianWordDivide.value k z (d+w*c) (z+w) _ _ t nz div sumSize nzSize le_rfl
    ((edge.le.trans ez).trans zplus) sumWord denT).2

#print axioms printed
#print axioms value
end Paper7.PermissionTransferCombined
