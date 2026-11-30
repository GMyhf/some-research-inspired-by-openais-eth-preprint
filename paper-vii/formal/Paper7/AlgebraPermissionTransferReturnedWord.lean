import Paper7.AlgebraPermissionTransferNormalizeReply
import Paper7.AlgebraPermissionTransferSignedResize

/-! From the raw oracle word and its real polarity bits, construct
all constants, remove the unit and normalize into the Cramer working
width at a prescribed slot. The raw response is never pre-decoded. -/
namespace Paper7.PermissionTransferReturnedWord
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def seed (p t:ℕ):List Row:=[PermissionGaussianBootWords.set t true]++bitRows p t (t+1)
def seedT (p t:Term u):Family u:=.seq (PermissionGaussianBootWords.setT t true) (bitTemplate p t (t.plus (.constant 1)))
theorem seeded (p t:Term u) (v:Fin u→ℕ):(seedT p t).rows v=seed (p.eval v) (t.eval v):=by
  simp only [seedT,Family.rows,PermissionGaussianBootWords.setT,gateTemplate,bit_template,Term.plus,Term.eval,Bin.eval,
    seed,PermissionGaussianBootWords.set,gate]
theorem ready (p t:ℕ) (m:ℤ→Bool):let b:=rows 0 m (seed p t)
    (∀i:ℕ,i<t → b i=m i) ∧ view b (t+1) p=encode p (1:Word p):=by
  let b:=writeRow 0 m (PermissionGaussianBootWords.set t true)
  have bit:b t=true:=by simp [b,PermissionGaussianBootWords.set,gate_value]
  have val:=bit_word p t (t+1) b (by omega)
  simp only [seed,rows_append,rows]
  refine ⟨fun i hi=>?_,by simpa only [bit,NativeBoolean.bit,if_true] using val⟩
  change rows 0 b (bitRows p t (t+1)) i=m i
  rw [bit_old p t (t+1) b i (by omega)]
  simp (disch:=omega) [b,PermissionGaussianBootWords.set,gate_value,if_neg]

def code_ (k w raw flags n dst tmp:ℕ):List Row:=let p:=k+1;let one:=tmp+1;let b:=one+p
  let x:=PermissionTransferNormalizeReply.stop p b n;let a:=x+p
  seed p tmp++PermissionTransferNormalizeReply.code_ p raw flags n one b++
    PermissionTransferSignedResize.code_ k w x a++copyRows w (PermissionTransferSignedResize.output p w a) dst
def emit (k w raw flags n dst tmp:Term u):Family u:=let p:=k.plus (.constant 1);let one:=tmp.plus (.constant 1);let b:=one.plus p
  let x:=PermissionTransferNormalizeReply.stopT p b n;let a:=x.plus p
  .seq (.seq (.seq (seedT p tmp) (PermissionTransferNormalizeReply.emit p raw flags n one b))
    (PermissionTransferSignedResize.emit k w x a)) (copyTemplate w (PermissionTransferSignedResize.outputT p w a) dst)

theorem printed (k w raw flags n dst tmp:Term u) (v:Fin u→ℕ):(emit k w raw flags n dst tmp).rows v=
    code_ (k.eval v) (w.eval v) (raw.eval v) (flags.eval v) (n.eval v) (dst.eval v) (tmp.eval v):=by
  simp only [emit,Family.rows,seeded,PermissionTransferNormalizeReply.printed,PermissionTransferNormalizeReply.stop_eval,
    PermissionTransferSignedResize.printed,PermissionTransferSignedResize.out_eval,copy_template,Term.plus,Term.eval,Bin.eval,code_]

theorem value (k w raw flags n dst tmp:ℕ) (m:ℤ→Bool) (x:Word (k+1)) (z:ℤ) (bits:ℕ→Bool)
    (rf:raw+(k+1)≤tmp) (ff:flags+n≤tmp) (df:dst+w≤tmp) (small:z.natAbs<2^k)
    (eq:x=(PermissionTransferPolarityProduct.total (k+1) bits n:Word (k+1))*(z:Word (k+1)))
    (src:view m raw (k+1)=encode (k+1) x) (pol:∀i<n,m (flags+i:ℕ)=bits i):
    let R:=rows 0 m (code_ k w raw flags n dst tmp)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (z:Word w):=by
  let p:=k+1;let one:=tmp+1;let b:=one+p;let a:=PermissionTransferNormalizeReply.stop p b n;let d:=a+p
  let s:=rows 0 m (seed p tmp);let t:=rows 0 s (PermissionTransferNormalizeReply.code_ p raw flags n one b)
  let u:=rows 0 t (PermissionTransferSignedResize.code_ k w a d)
  have tb:tmp≤b:=by dsimp [b,one];omega
  have ba:b≤a:=by
    unfold a PermissionTransferNormalizeReply.stop PermissionTransferNormalizeReply.start PermissionTransferNormalizeReply.inv_ PermissionTransferOddInverse.slot PermissionTransferPolarityScan.slot
    omega
  have ad:a≤d:=Nat.le_add_right ..
  obtain ⟨s0,U⟩:=ready p tmp m
  have raw':view s raw p=encode p x:=(below_view m s tmp raw p s0 rf).trans src
  obtain ⟨t0,normal⟩:=PermissionTransferNormalizeReply.value p raw flags n one b s x bits (rf.trans tb) (ff.trans tb) le_rfl raw'
    (fun i hi=>(s0 _ (by omega)).trans (pol i hi)) U
  have norm:view t a p=encode p (z:Word p):=by
    apply normal.trans
    apply congrArg (encode p)
    let V:=PermissionTransferPolarityProduct.total p bits n
    change x*(↑V⁻¹:Word p)=(z:Word p)
    have q:x=(V:Word p)*(z:Word p):=eq
    rw [q,mul_right_comm (V:Word p) (z:Word p) (↑V⁻¹:Word p),Units.mul_inv,one_mul]
  obtain ⟨u0,res⟩:=PermissionTransferSignedResize.value k w a d t z small le_rfl norm
  have late:d≤PermissionTransferSignedResize.output p w d:=by
    unfold PermissionTransferSignedResize.output PermissionTransferSignedResize.center PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch
    omega
  rw [code_,rows_append,rows_append,rows_append]
  exact ⟨fun i hi=>(copy_other _ _ _ _ u (.inl hi)).trans ((u0 i (by omega)).trans ((t0 i (by omega)).trans (s0 i (by omega)))),
    (copy_value w (PermissionTransferSignedResize.output p w d) dst u (.inr (by omega))).trans res⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferReturnedWord
