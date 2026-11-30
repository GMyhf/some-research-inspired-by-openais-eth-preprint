import Paper7.NormalBarrierSparseCountOperand

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def addInto (L a b:Term k):Family k:=
  let d:=b.plus L;let s:=d.plus L
  .seq (addTemplate L a b d s false) (copyTemplate L d a)

theorem added (L a b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:Word (L.eval v))
    (fit:a.eval v+L.eval v≤b.eval v) (first:view m (a.eval v) (L.eval v)=encode _ x)
    (second:view m (b.eval v) (L.eval v)=encode _ y):
    let z:=rows 0 m ((addInto L a b).rows v)
    agree (a.eval v) z m ∧ view z (a.eval v) (L.eval v)=encode _ (x+y):=by
  let n:=L.eval v;let A:=a.eval v;let B:=b.eval v;let D:=B+n;let S:=D+n
  let mid:=rows 0 m (addRows n A B D S false)
  have cols:=word_add n A B D S m x y (by dsimp [D,B,n,A];omega) le_rfl le_rfl first second
  simp only [addInto,Family.rows,rows_append,add_template,copy_template,plusValue]
  refine ⟨?_,(copy_value n D A mid (Or.inr (by dsimp [D,B,n,A];omega))).trans cols⟩
  intro j hj
  exact (copy_other n D A j mid (Or.inl hj)).trans (add_old n A B D S m false (fit.trans (Nat.le_add_right ..)) le_rfl le_rfl j (by
    change j<A at hj;change A+n≤B at fit;change j<B+n;omega))

def prepareFull (W S ms a acc L H:Term k):Family k:=
  let second:=widthT H S;let d:=widthT second W
  .seq (frequencies S W a ms H) (.seq (operand W S H second L d) (addInto L acc (operandAt L d)))

theorem sumWritten (W S ms a acc L H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (ts:List (SparseRecognition.Support w))
    (J:Finset (Fin ts.length)) (size_:S.eval v=ts.length) (dim:W.eval v=w)
    (fit:acc.eval v+L.eval v≤H.eval v) (data_:Record ts J m (a.eval v) (ms.eval v) (H.eval v))
    (x:ℤ) (old:view m (acc.eval v) (L.eval v)=encode _ (x:Word (L.eval v))):
    let out:=rows 0 m ((prepareFull W S ms a acc L H).rows v)
    agree (acc.eval v) out m ∧ view out (acc.eval v) (L.eval v)=encode _ ((x+term ts J:ℤ):Word (L.eval v)):=by
  let B:=widthT H S;let D:=widthT B W;let a':=operandAt L D
  let q:=rows 0 m ((frequencies S W a ms H).rows v);let z:=rows 0 q ((operand W S H B L D).rows v)
  have ans:=counted S W a ms H v m ts J size_ dim data_
  have bv:B.eval v=H.eval v+NativeGraphCounter.width ts.length:=by dsimp only [B];rw [widthT,plusValue,NativeGraphCounter.fee,size_]
  have dv:D.eval v=B.eval v+NativeGraphCounter.width w:=by dsimp only [D];rw [widthT,plusValue,NativeGraphCounter.fee,dim]
  have HD:H.eval v≤D.eval v:=by omega
  have tab:Table q (H.eval v) (S.eval v) J.card (D.eval v):=by
    rw [size_];refine ⟨Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _),?_⟩
    intro t ht;refine ⟨?_,ans.2.1 t ht⟩
    have loc:=NativeGraphCounter.inside (H.eval v) ts.length t ht;omega
  have union_:Table q (B.eval v) (W.eval v) (group ts J).card (D.eval v):=by
    rw [dim];refine ⟨Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _),?_⟩
    intro t ht;exact ⟨dv ▸ NativeGraphCounter.inside (B.eval v) w t ht,ans.2.2 t ht⟩
  have op:=written W S H B L D v q J.card (group ts J).card tab union_
  have dest:D.eval v≤a'.eval v:=by
    change D.eval v≤(PermissionGaussianNegate.oT L (signedBase L D)).eval v
    simp only [PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,signedBase,plusValue,Term.times_value,Term.eval];omega
  have before:agree (H.eval v) z m:=fun i hi=>(op.1 _ (hi.trans_le HD)).trans (ans.1 _ hi)
  have prior: view z (acc.eval v) (L.eval v)=encode _ (x:Word (L.eval v)):=(below_view m z (H.eval v) _ _ before fit).trans old
  have word:view z (a'.eval v) (L.eval v)=encode _ ((term ts J:ℤ):Word (L.eval v)):=by
    have eq:weight (W.eval v) J.card (group ts J).card=term ts J:=by rw [dim];rfl
    exact op.2.trans (congrArg (fun v:ℤ=>encode (L.eval _) (v:Word (L.eval _))) eq)
  have finish:=added L acc a' v z _ _ (fit.trans (HD.trans dest)) prior word
  simp only [prepareFull,Family.rows,rows_append]
  exact ⟨fun i hi=>(finish.1 _ hi).trans (before _ (by omega)),finish.2.trans (by rw [Int.cast_add])⟩

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.added
#print axioms Paper7.NormalBarrier.SparseCount.sumWritten
