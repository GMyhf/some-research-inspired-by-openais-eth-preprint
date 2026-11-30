import Paper7.AlgebraPermissionTransferDot

/-! Generate an actual small fixed signed coefficient beside a working
bank. Its magnitude is built from repeated copies of the stored one
and its sign is an ordinary printed constant row. -/
namespace Paper7.PermissionTransferLiteral
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code_ (z:ℤ) (w one dst tmp:ℕ):List Row:=let s:=tmp+w;let d:=s+1
  PermissionTransferDot.code_ w z.natAbs (fun _=>one) (fun _=>one) one tmp s++
    [PermissionGaussianBootWords.set s (decide (z<0))]++PermissionGaussianNegate.code_ w tmp s d++
    copyRows w (PermissionGaussianNegate.out w d) dst

def emit (z:ℤ) (w one dst tmp:Term u):Family u:=let s:=tmp.plus w;let d:=s.plus (.constant 1)
  .seq (.seq (.seq (PermissionTransferDot.emit w (.constant z.natAbs) one.up one.up one tmp s)
    (PermissionGaussianBootWords.setT s (decide (z<0)))) (PermissionGaussianNegate.emit w tmp s d))
    (copyTemplate w (PermissionGaussianNegate.oT w d) dst)

theorem printed (z:ℤ) (w one dst tmp:Term u) (p:Fin u→ℕ):
    (emit z w one dst tmp).rows p=code_ z (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p):=by
  simp only [emit,Family.rows,PermissionTransferDot.printed,PermissionGaussianBootWords.setT,gateTemplate,
    PermissionGaussianNegate.printed,copy_template,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
    Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,code_,PermissionGaussianBootWords.set,gate,
    PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]

theorem value (z:ℤ) (w one dst tmp:ℕ) (m:ℤ→Bool) (unit_:view m one w=encode w (1:Word w))
    (os:one+w≤tmp) (ds:dst+w≤tmp):
    let R:=rows 0 m (code_ z w one dst tmp)
    (∀i:ℕ,i<dst→R i=m i) ∧ view R dst w=encode w (z:Word w):=by
  let s:=tmp+w;let d:=s+1
  let a:=rows 0 m (PermissionTransferDot.code_ w z.natAbs (fun _=>one) (fun _=>one) one tmp s)
  let b:=writeRow 0 a (PermissionGaussianBootWords.set s (decide (z<0)))
  let t:=rows 0 b (PermissionGaussianNegate.code_ w tmp s d)
  have ts:tmp≤s:=Nat.le_add_right ..
  obtain ⟨old,full⟩:=PermissionTransferDot.value w z.natAbs (fun _=>one) (fun _=>one) one tmp s m (fun _=>1) (fun _=>1)
    (fun _ _=>os.trans ts) (fun _ _=>os.trans ts) (os.trans ts) le_rfl (fun _ _=>unit_) (fun _ _=>unit_) unit_
  have count:((List.range z.natAbs).map (fun _=>(1:Word w)*1)).sum=(z.natAbs:Word w):=by simp
  have mag:view a tmp w=encode w (z.natAbs:Word w):=full.trans (congrArg (encode w) count)
  have keep (j:ℕ) (hj:j<s):b j=a j:=by simp (disch:=omega) [b,PermissionGaussianBootWords.set,gate_value,if_neg]
  have bit:b s=PermissionDivisionSign.neg z:=by simp [b,PermissionGaussianBootWords.set,gate_value,PermissionDivisionSign.neg]
  have pos:view b tmp w=encode w (z.natAbs:Word w):=(below_view a b s tmp w keep le_rfl).trans mag
  have val:=PermissionGaussianNegate.word w tmp s d b (z.natAbs:Word w) (by omega) (by omega) pos
  rw [bit,PermissionGaussianSignedWord.signed] at val
  have end_:d≤PermissionGaussianNegate.out w d:=by unfold PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega
  simp only [code_,rows_append,rows]
  refine ⟨fun i hi=>(copy_other _ _ _ _ t (.inl hi)).trans ((PermissionGaussianNegate.before _ _ _ d b i (by omega)).trans
    ((keep i (by omega)).trans (old i (by omega)))),?_⟩
  exact (copy_value w (PermissionGaussianNegate.out w d) dst t (.inr (by omega))).trans val

#print axioms printed
#print axioms value
end Paper7.PermissionTransferLiteral
