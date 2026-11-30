import Paper7.AlgebraPermissionTransferSamplePower
import Paper7.AlgebraPermissionTransferMonoRows
import Paper7.AlgebraPermissionTransferRankList

/-! Store a sample monomial or identity monomial in its prescribed
output slot. Temporary factors and every modular product lie above
the protected table, so the next cell may reuse the same workspace. -/
namespace Paper7.PermissionTransferTableCell
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferRankList PermissionTransferCompute PermissionTransferFourRows

def exps (h:ℕ) (t:Axes):=h-(t.1+t.2.1+t.2.2)
def store (w x one dst a h:ℕ) (t:Axes):List Row:=
  PermissionTransferMonoRows.code_ w x one a t.1 t.2.1 t.2.2 (exps h t)++
    copyRows w (PermissionTransferMonoRows.stop w a t.1 t.2.1 t.2.2 (exps h t)) dst
def storeT (w x one dst a h i j k:Term u):Family u:=let l:=h.minus ((i.plus j).plus k)
  .seq (PermissionTransferMonoRows.emit w x one a i j k l) (copyTemplate w (PermissionTransferMonoRows.stopT w a i j k l) dst)
theorem stored (w x one dst a h i j k:Term u) (p:Fin u→ℕ):(storeT w x one dst a h i j k).rows p=
    store (w.eval p) (x.eval p) (one.eval p) (dst.eval p) (a.eval p) (h.eval p) (i.eval p,j.eval p,k.eval p):=by
  simp only [storeT,Family.rows,PermissionTransferMonoRows.printed,PermissionTransferMonoRows.stopped,copy_template,Term.minus,
    Term.plus,Term.eval,Bin.eval,store,exps]

def result (v:Four) (h:ℕ) (t:Axes):ℤ:=PermissionTransferMonoRows.number v t.1 t.2.1 t.2.2 (exps h t)
theorem save (w x one dst a h:ℕ) (t:Axes) (m:ℤ→Bool) (v:Four) (fit:x+w*4≤a) (u:one+w≤a) (target:dst+w≤a)
    (src:Holds w x m v) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (store w x one dst a h t)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (result v h t:Word w):=by
  let l:=exps h t;let end_:=PermissionTransferMonoRows.stop w a t.1 t.2.1 t.2.2 l
  let tmp:=rows 0 m (PermissionTransferMonoRows.code_ w x one a t.1 t.2.1 t.2.2 l)
  obtain ⟨keep,value⟩:=PermissionTransferMonoRows.value w x one a t.1 t.2.1 t.2.2 l m v fit u src unit_
  have bound:a≤end_:=by unfold end_ PermissionTransferMonoRows.stop PermissionTransferWordPower.slot;omega
  rw [store,rows_append]
  exact ⟨fun z hz=>(copy_other _ _ _ _ tmp (.inl hz)).trans (keep z (by omega)),
    (copy_value w end_ dst tmp (.inr (target.trans bound))).trans value⟩

def code_ (w one dst tmp h:ℕ) (s t:Axes):List Row:=let x:=PermissionTransferSamplePower.stop w tmp s.1 s.2.1 s.2.2
  PermissionTransferSamplePower.code_ w one tmp s.1 s.2.1 s.2.2++store w x one dst (x+w*4) h t
def ident (w one dst tmp h:ℕ) (t:Axes):List Row:=PermissionTransferFourConst.code_ eye w one tmp++store w tmp one dst (tmp+w*4) h t

def emit (w one dst tmp h r s z i j k:Term u):Family u:=let x:=PermissionTransferSamplePower.stopT w tmp r s z
  .seq (PermissionTransferSamplePower.emit w one tmp r s z) (storeT w x one dst (x.plus (w.times (.constant 4))) h i j k)
def emitId (w one dst tmp h i j k:Term u):Family u:=
  .seq (PermissionTransferFourConst.emit eye w one tmp) (storeT w tmp one dst (tmp.plus (w.times (.constant 4))) h i j k)

theorem printed (w one dst tmp h r s z i j k:Term u) (p:Fin u→ℕ):(emit w one dst tmp h r s z i j k).rows p=
    code_ (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p) (r.eval p,s.eval p,z.eval p) (i.eval p,j.eval p,k.eval p):=by
  simp only [emit,Family.rows,PermissionTransferSamplePower.printed,PermissionTransferSamplePower.stopped,stored,
    Term.plus,Term.times_value,Term.eval,Bin.eval,code_]

theorem printed_id (w one dst tmp h i j k:Term u) (p:Fin u→ℕ):(emitId w one dst tmp h i j k).rows p=
    ident (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p) (i.eval p,j.eval p,k.eval p):=by
  simp only [emitId,Family.rows,PermissionTransferFourConst.printed,stored,Term.plus,Term.times_value,Term.eval,Bin.eval,ident]

theorem value (w one dst tmp h:ℕ) (s t:Axes) (m:ℤ→Bool) (u:one+w≤tmp) (d:dst+w≤tmp) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w one dst tmp h s t)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (result (iterate start (PermissionClausePath.letters s.1 s.2.1 s.2.2)) h t:Word w):=by
  let x:=PermissionTransferSamplePower.stop w tmp s.1 s.2.1 s.2.2
  let p:=rows 0 m (PermissionTransferSamplePower.code_ w one tmp s.1 s.2.1 s.2.2)
  obtain ⟨keep,X⟩:=PermissionTransferSamplePower.value w one tmp s.1 s.2.1 s.2.2 m u unit_
  have late:tmp≤x:=by unfold x PermissionTransferSamplePower.stop PermissionTransferSamplePower.loadAt PermissionTransferFourPower.atSlot;omega
  obtain ⟨kk,vv⟩:=save w x one dst (x+w*4) h t p _ le_rfl (by omega) (by omega) X ((below_view m p tmp one w keep u).trans unit_)
  rw [code_,rows_append];exact ⟨fun i hi=>(kk i hi).trans (keep i (by omega)),vv⟩

theorem id_value (w one dst tmp h:ℕ) (t:Axes) (m:ℤ→Bool) (u:one+w≤tmp) (d:dst+w≤tmp) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (ident w one dst tmp h t)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (result eye h t:Word w):=by
  let p:=rows 0 m (PermissionTransferFourConst.code_ eye w one tmp)
  obtain ⟨keep,X⟩:=PermissionTransferFourConst.value eye w one tmp m u unit_
  obtain ⟨kk,vv⟩:=save w tmp one dst (tmp+w*4) h t p _ le_rfl (by omega) (by omega) X ((below_view m p tmp one w keep u).trans unit_)
  rw [ident,rows_append];exact ⟨fun i hi=>(kk i hi).trans (keep i (by omega)),vv⟩

#print axioms value
#print axioms id_value
end Paper7.PermissionTransferTableCell
