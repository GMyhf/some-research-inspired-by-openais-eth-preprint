import Paper7.AlgebraPermissionTransferUnsignedResize

/-! A source-width top bit controls both physical negations. The
magnitude is resized between them; every low, extended and truncated
bit therefore represents the same centered integer in the target ring. -/
namespace Paper7.PermissionTransferSignedResize
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def center (p d:ℕ):=PermissionGaussianNegate.out p d+p
def output (p w d:ℕ):=PermissionGaussianNegate.out w (center p d+w)
def code_ (k w a d:ℕ):List Row:=let p:=k+1;let t:=center p d
  PermissionGaussianNegate.code_ p a (a+k) d++
  PermissionTransferUnsignedResize.code_ p w (PermissionGaussianNegate.out p d) t++
  PermissionGaussianNegate.code_ w t (a+k) (t+w)
def centerT (p d:Term u):=(PermissionGaussianNegate.oT p d).plus p
def outputT (p w d:Term u):=PermissionGaussianNegate.oT w ((centerT p d).plus w)
def emit (k w a d:Term u):Family u:=let p:=k.plus (.constant 1);let flag:=a.plus k;let t:=centerT p d
  .seq (.seq (PermissionGaussianNegate.emit p a flag d)
    (PermissionTransferUnsignedResize.emit p w (PermissionGaussianNegate.oT p d) t))
    (PermissionGaussianNegate.emit w t flag (t.plus w))

theorem out_eval (p w d:Term u) (v:Fin u→ℕ):(outputT p w d).eval v=output (p.eval v) (w.eval v) (d.eval v):=by
  simp only [outputT,centerT,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    output,center,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
theorem printed (k w a d:Term u) (v:Fin u→ℕ):(emit k w a d).rows v=code_ (k.eval v) (w.eval v) (a.eval v) (d.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianNegate.printed,PermissionTransferUnsignedResize.printed,centerT,PermissionGaussianNegate.oT,
    PermissionGaussianNegate.mT,Term.plus,Term.times_value,Term.eval,Bin.eval,code_,center,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,
    PermissionGaussianNegate.scratch]

theorem value (k w a d:ℕ) (m:ℤ→Bool) (z:ℤ) (small:z.natAbs<2^k) (fit:a+(k+1)≤d)
    (raw:view m a (k+1)=encode (k+1) (z:Word (k+1))):
    let R:=rows 0 m (code_ k w a d)
    (∀i:ℕ,i<d → R i=m i) ∧ view R (output (k+1) w d) w=encode w (z:Word w):=by
  let p:=k+1;let f:=a+k;let a':=PermissionGaussianNegate.out p d;let t:=center p d
  let s:=rows 0 m (PermissionGaussianNegate.code_ p a f d)
  let b:=rows 0 s (PermissionTransferUnsignedResize.code_ p w a' t)
  have dt:d≤t:=by unfold t center PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega
  have small':z.natAbs<2^p:=small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
  have fs:f<d:=by dsimp [f];omega
  have s1 (j:ℕ) (hj:j<d):s j=m j:=PermissionGaussianNegate.before _ _ _ _ _ j hj
  have mag:view s a' p=BitStream.low p z.natAbs []:=PermissionGaussianNegate.absolute k a d m z small fit raw
  obtain ⟨prev,val⟩:=PermissionTransferUnsignedResize.value p w a' t s z.natAbs small' le_rfl mag
  have sign:b f=PermissionDivisionSign.neg z:=(prev f (fs.trans_le dt)).trans ((s1 f fs).trans (PermissionGaussianSignedWord.memory_sign k a m z small raw))
  have v:view b t w=encode w (z.natAbs:Word w):=val.trans (encode_cast w z.natAbs).symm
  have result:=PermissionGaussianNegate.word w t f (t+w) b (z.natAbs:Word w) le_rfl (by omega) v
  rw [sign,PermissionGaussianSignedWord.signed] at result
  rw [code_,rows_append,rows_append]
  exact ⟨fun i hi=>(PermissionGaussianNegate.before w t f (t+w) b i ((hi.trans_le dt).trans_le (Nat.le_add_right ..))).trans ((prev i (hi.trans_le dt)).trans (s1 i hi)),result⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferSignedResize
