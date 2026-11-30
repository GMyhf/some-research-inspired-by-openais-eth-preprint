import Paper7.AlgebraPermissionTransferGramRows
import Paper7.AlgebraPermissionGaussianDetCall

/-! Materialize one entire normal matrix or Cramer replacement, then
run the physical determinant on that same window and save its result.
The original sample words and every previous cofactor remain in RAM. -/
namespace Paper7.PermissionTransferGramDet
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRectangle PermissionGaussianCapacity

def matrix (r c j:ℕ) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ):ZSquare c:=fun i k=>
  if k.val=j then V i else ((List.range r).map (fun s=>A s i*A s k)).sum

theorem cast_entry (w r c j:ℕ) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ) (i k:Fin c):
    PermissionTransferGramRows.entry r j (fun u v=>(A u v:Word w)) (fun v=>(V v:Word w)) i k=(matrix r c j A V i k:Word w):=by
  unfold PermissionTransferGramRows.entry matrix
  by_cases h:k.val=j
  · simp only [h,if_true]
  · simp only [if_neg h,Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul]

def outT (N b:Term u):Term u:=let w:=(PermissionGaussianMachine.precT N b).plus (.constant 1)
  let tap:=(PermissionGaussianBootWords.startT w N).plus (N.times (PermissionGaussianOffsets.strideT w N))
  PermissionGaussianNegate.endT w (PermissionGaussianOffsets.matrixT w tap)

theorem out_eval (N b:Term u) (p:Fin u→ℕ):(outT N b).eval p=PermissionGaussianMachine.output (N.eval p) (b.eval p):=by
  simp only [outT,PermissionGaussianMachine.precT,PermissionGaussianNegate.endT,PermissionGaussianNegate.oT,
    PermissionGaussianNegate.mT,PermissionGaussianOffsets.matrixT,PermissionGaussianOffsets.liveT,
    PermissionGaussianBootWords.startT,PermissionGaussianBootWords.oneT,PermissionGaussianOffsets.capT,
    PermissionGaussianOffsets.stride_eval,Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionGaussianMachine.output,
    PermissionGaussianFinish.output,PermissionGaussianStages.close,PermissionGaussianBootWords.start,PermissionGaussianBootWords.one,
    PermissionGaussianOffsets.cap,PermissionGaussianOffsets.matrix,PermissionGaussianNegate.end_,PermissionGaussianNegate.out,
    PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch,precision,work,PermissionGaussianPhysicalCells.bits]

def code_ (r c b a v one dst tmp j:ℕ):List Row:=let w:=precision c b+1
  PermissionTransferGramRows.code_ w r c a v one tmp j++PermissionGaussianDetCall.code_ c b tmp++
  copyRows w (tmp+PermissionGaussianMachine.output c b) dst

def emit (r c b a v one dst tmp j:Term u):Family u:=let w:=(PermissionGaussianMachine.precT c b).plus (.constant 1)
  .seq (.seq (PermissionTransferGramRows.emit w r c a v one tmp j) (PermissionGaussianDetCall.emit c b tmp))
    (copyTemplate w (tmp.plus (outT c b)) dst)

theorem printed (r c b a v one dst tmp j:Term u) (p:Fin u→ℕ):
    (emit r c b a v one dst tmp j).rows p=code_ (r.eval p) (c.eval p) (b.eval p) (a.eval p) (v.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (j.eval p):=by
  simp only [emit,Family.rows,PermissionTransferGramRows.printed,PermissionGaussianDetCall.printed,copy_template,
    out_eval,PermissionGaussianMachine.precT,Term.plus,Term.times_value,Term.eval,Bin.eval,code_,precision,work,PermissionGaussianPhysicalCells.bits]

theorem value (r c b a v one dst tmp j:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→ℤ) (V:ℕ→ℤ)
    (height:Height (matrix r c j A V) b) (ar:a+(precision c b+1)*(r*c)≤tmp) (vr:v+(precision c b+1)*c≤tmp)
    (u:one+(precision c b+1)≤tmp) (dest:dst+(precision c b+1)≤tmp)
    (raw:holds (precision c b+1) a r c m (fun i k=>(A i k:Word (precision c b+1))))
    (vec:∀ i < c,view m (v+(precision c b+1)*i) (precision c b+1)=encode (precision c b+1) (V i:Word (precision c b+1)))
    (unit_:view m one (precision c b+1)=encode (precision c b+1) (1:Word (precision c b+1))):
    let w:=precision c b+1;let R:=rows 0 m (code_ r c b a v one dst tmp j)
    (∀ i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w ((matrix r c j A V).det:Word w):=by
  let w:=precision c b+1;let Z:=matrix r c j A V
  let g:=rows 0 m (PermissionTransferGramRows.code_ w r c a v one tmp j)
  let d:=rows 0 g (PermissionGaussianDetCall.code_ c b tmp)
  obtain ⟨save,table_⟩:=PermissionTransferGramRows.value w r c a v one tmp j m _ _ ar vr u raw vec unit_
  have data:PermissionGaussianTables.Holds w tmp g Z:=fun i k=>(table_ i k i.isLt k.isLt).trans (congrArg (encode w) (cast_entry w r c j A V i k))
  obtain ⟨old,done_⟩:=PermissionGaussianDetCall.run_ c b tmp g Z height data
  rw [code_,rows_append,rows_append]
  exact ⟨fun i hi=>(copy_other _ _ _ _ d (.inl hi)).trans ((old i (by omega)).trans (save i (by omega))),
    (copy_value w _ dst d (.inr (dest.trans (Nat.le_add_right ..)))).trans done_⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferGramDet
