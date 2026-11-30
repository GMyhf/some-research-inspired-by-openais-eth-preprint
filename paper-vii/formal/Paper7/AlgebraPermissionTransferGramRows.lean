import Paper7.AlgebraPermissionTransferDot

/-! Compute an entire Gram matrix or a requested Cramer replacement
from the real sample table and the real target vector. Each cell
uses a full row loop or a physical copy of its replacement entry. -/
namespace Paper7.PermissionTransferGramRows
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle

def cell (w r c a v one d j i k:ℕ):List Row:=let dst:=addr w d c i k;let tmp:=d+w*(c*c)
  if k=j then copyRows w (v+w*i) dst else
    PermissionTransferDot.code_ w r (fun s=>addr w a c s i) (fun s=>addr w a c s k) one dst tmp

def code_ (w r c a v one d j:ℕ):List Row:=schedule c c (cell w r c a v one d j)
def cellT (w r c a v one d j i k:Term u):Family u:=let s:Term (u+1):=.var (Fin.last u)
  let dst:=PermissionGaussianSchurTable.atT w d c i k;let tmp:=d.plus (w.times (c.times c))
  .branch k j (copyTemplate w (v.plus (w.times i)) dst)
    (PermissionTransferDot.emit w r (PermissionGaussianSchurTable.atT w.up a.up c.up s i.up)
      (PermissionGaussianSchurTable.atT w.up a.up c.up s k.up) one dst tmp)
def emit (w r c a v one d j:Term u):Family u:=.each c (.each c.up (cellT w.up.up r.up.up c.up.up a.up.up
  v.up.up one.up.up d.up.up j.up.up (.var (Fin.last u).castSucc) (.var (Fin.last (u+1)))))

theorem cell_printed (w r c a v one d j i k:Term u) (p:Fin u→ℕ):
    (cellT w r c a v one d j i k).rows p=cell (w.eval p) (r.eval p) (c.eval p) (a.eval p)
      (v.eval p) (one.eval p) (d.eval p) (j.eval p) (i.eval p) (k.eval p):=by
  simp only [cellT,Family.rows,copy_template,PermissionTransferDot.printed,PermissionGaussianSchurTable.atT,
    Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,cell,addr]

theorem printed (w r c a v one d j:Term u) (p:Fin u→ℕ):
    (emit w r c a v one d j).rows p=code_ (w.eval p) (r.eval p) (c.eval p) (a.eval p) (v.eval p) (one.eval p) (d.eval p) (j.eval p):=by
  simp only [emit,Family.rows,cell_printed,Term.lifted,Term.eval,extend,Fin.lastCases_last,Fin.lastCases_castSucc,code_,schedule]

def entry (r j:ℕ) (A:ℕ→ℕ→Word w) (v:ℕ→Word w) (i k:ℕ):Word w:=
  if k=j then v i else ((List.range r).map (fun x=>A x i*A x k)).sum

theorem value (w r c a v one d j:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→Word w) (V:ℕ→Word w)
    (ar:a+w*(r*c)≤d) (vr:v+w*c≤d) (u:one+w≤d)
    (raw:holds w a r c m A) (vec:∀ i < c,view m (v+w*i) w=encode w (V i)) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w r c a v one d j)
    (∀i:ℕ,i<d → R i=m i) ∧ holds w d c c R (entry r j A V):=by
  apply PermissionGaussianRectangle.scan
  intro i k hi hk b old
  let t:=d+w*(c*c);let dst:=addr w d c i k
  have dt:d≤t:=Nat.le_add_right ..
  have fit:dst+w≤t:=bounded hi hk w d
  have vd:v+w*i+w≤d:=(PermissionJetProductCell.after w v i c hi).trans vr
  have slot: d≤dst:=Nat.le_add_right ..
  have pos (l s:ℕ) (hl:l<r) (hs:s<c):addr w a c l s+w≤d:=(bounded hl hs w a).trans ar
  have value_ (l s:ℕ) (hl:l<r) (hs:s<c):view b (addr w a c l s) w=encode w (A l s):=
    (below_view m b d _ w old (pos l s hl hs)).trans (raw l s hl hs)
  unfold cell entry
  by_cases same:k=j
  · simp only [if_pos same]
    exact ⟨fun q hq=>copy_other _ _ _ _ _ (.inl hq),(copy_value w (v+w*i) dst b (.inl (vd.trans slot))).trans
      ((below_view m b d _ w old vd).trans (vec i hi))⟩
  · simp only [if_neg same]
    exact PermissionTransferDot.value w r (fun s=>addr w a c s i) (fun s=>addr w a c s k) one dst t b (fun s=>A s i) (fun s=>A s k)
      (fun s hs=>(pos s i hs hi).trans dt) (fun s hs=>(pos s k hs hk).trans dt) (u.trans dt) fit
      (fun s hs=>value_ s i hs hi) (fun s hs=>value_ s k hs hk) ((below_view m b d one w old u).trans unit_)

#print axioms printed
#print axioms value
end Paper7.PermissionTransferGramRows
