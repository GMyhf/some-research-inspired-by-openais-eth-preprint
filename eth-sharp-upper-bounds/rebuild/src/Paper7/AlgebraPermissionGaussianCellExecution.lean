import Paper7.AlgebraPermissionGaussianNumerator
import Paper7.AlgebraPermissionGaussianPhysicalCells
import Paper7.NativeBinaryCopy

/-! One complete physical Bareiss update at arbitrary persistent RAM
addresses. The two products, signed difference, exact division, and
writeback are evaluated on the same bank of words. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionGaussianCellExecution
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianNumerator

def source (k d:ℕ):=PermissionGaussianNumerator.end_ (k+1) d
def result (k d:ℕ):=PermissionGaussianWordDivide.result k (source k d)
def code_ (k a b c e previous d:ℕ):List Row:=PermissionGaussianNumerator.code_ (k+1) a b c e d++
  PermissionGaussianWordDivide.code_ k (out (k+1) d) previous (source k d)

def resT (k d:Term n):=let w:=k.plus (.constant 1)
  PermissionGaussianWordDivide.resT k (PermissionGaussianNumerator.endT w d)
def emit (k a b c e previous d:Term n):Family n:=let w:=k.plus (.constant 1)
  .seq (PermissionGaussianNumerator.emit w a b c e d)
    (PermissionGaussianWordDivide.emit k (outT w d) previous (PermissionGaussianNumerator.endT w d))

theorem printed (k a b c e previous d:Term n) (v:Fin n→ℕ):(emit k a b c e previous d).rows v=
    code_ (k.eval v) (a.eval v) (b.eval v) (c.eval v) (e.eval v) (previous.eval v) (d.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianNumerator.printed,PermissionGaussianWordDivide.printed,code_,
    outT,PermissionGaussianNumerator.endT,subT,nT,cT,pT,acc_term,out,source,PermissionGaussianNumerator.end_,
    subAt,next,carry,pOut,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem value (k a b c e previous d:ℕ) (x y z h den:ℤ) (m:ℤ→Bool)
    (ha:a+(k+1)≤d) (hb:b+(k+1)≤d) (hc:c+(k+1)≤d) (he:e+(k+1)≤d) (hp:previous+(k+1)≤d)
    (av:view m a (k+1)=encode (k+1) (x:Word (k+1))) (bv:view m b (k+1)=encode (k+1) (y:Word (k+1)))
    (cv:view m c (k+1)=encode (k+1) (z:Word (k+1))) (ev:view m e (k+1)=encode (k+1) (h:Word (k+1)))
    (pv:view m previous (k+1)=encode (k+1) (den:Word (k+1)))
    (nz:den≠0) (exact_:den∣x*y-z*h) (num:(x*y-z*h).natAbs<2^k) (dw:den.natAbs<2^k):
    let R:=rows 0 m (code_ k a b c e previous d)
    (∀i:ℕ,i<d → R i=m i) ∧ view R (result k d) (k+1)=encode (k+1) (((x*y-z*h)/den:ℤ):Word (k+1)):=by
  let w:=k+1
  let s:=rows 0 m (PermissionGaussianNumerator.code_ w a b c e d)
  obtain ⟨keep,ret⟩:=PermissionGaussianNumerator.value w a b c e d m _ _ _ _ ha hb hc he av bv cv ev
  have fit:out w d+w≤source k d:=(ranges w d).2.2.2
  have grow:d≤source k d:=by have l:=(ranges (k+1) d).2.2.1;unfold source PermissionGaussianNumerator.end_;omega
  have src:view s (out w d) w=encode w ((x*y-z*h:ℤ):Word w):=by simpa only [Int.cast_sub,Int.cast_mul] using ret
  have old:view s previous w=encode w (den:Word w):=(below_view m s d previous w keep hp).trans pv
  obtain ⟨lower,q⟩:=PermissionGaussianWordDivide.value k (out w d) previous (source k d) (x*y-z*h) den s nz exact_ num dw
    fit (hp.trans grow) src old
  rw [code_,rows_append]
  exact ⟨fun i hi=>(lower i (hi.trans_le grow)).trans (keep i hi),q⟩

theorem beyond (k d:ℕ):d≤result k d:=by
  simp only [result,source,PermissionGaussianWordDivide.result,PermissionGaussianDivideCore.out,
    PermissionGaussianNegate.out,PermissionGaussianNegate.end_,PermissionGaussianNegate.mux,
    PermissionGaussianNegate.scratch,PermissionGaussianDivideCore.flag,PermissionDivisionSweep.base,
    PermissionGaussianNumerator.end_,subAt,next,carry,pOut,acc];omega

theorem result_term (k d:Term n) (v:Fin n→ℕ):(resT k d).eval v=result (k.eval v) (d.eval v):=by
  simp only [resT,PermissionGaussianWordDivide.resT,PermissionGaussianDivideCore.outT,PermissionGaussianDivideCore.flagT,
    PermissionGaussianNegate.oT,PermissionGaussianNegate.endT,PermissionGaussianNegate.mT,PermissionDivisionPrinter.baseT,
    PermissionGaussianNumerator.endT,subT,nT,cT,pT,acc_term,Term.plus,Term.times_value,Term.eval,Bin.eval,result,source,
    PermissionGaussianWordDivide.result,PermissionGaussianDivideCore.out,PermissionGaussianNegate.out,
    PermissionGaussianNegate.end_,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch,PermissionGaussianDivideCore.flag,
    PermissionDivisionSweep.base,PermissionDivisionPhase.stride,PermissionGaussianNumerator.end_,subAt,next,carry,pOut]

def write (k a b c e previous dst d:ℕ):List Row:=code_ k a b c e previous d++copyRows (k+1) (result k d) dst
def writer (k a b c e previous dst d:Term n):Family n:=.seq (emit k a b c e previous d)
  (copyTemplate (k.plus (.constant 1)) (resT k d) dst)

theorem printed_write (k a b c e previous dst d:Term n) (v:Fin n→ℕ):
    (writer k a b c e previous dst d).rows v=write (k.eval v) (a.eval v) (b.eval v) (c.eval v)
      (e.eval v) (previous.eval v) (dst.eval v) (d.eval v):=by
  simp only [writer,Family.rows,printed,copy_template,result_term,write,Term.plus,Term.eval,Bin.eval]

theorem store (k a b c e previous dst d:ℕ) (m:ℤ→Bool) (ans:Word (k+1)) (dest:dst+(k+1)≤d)
    (core:let R:=rows 0 m (code_ k a b c e previous d)
      (∀i:ℕ,i<d → R i=m i) ∧ view R (result k d) (k+1)=encode (k+1) ans):
    let R:=rows 0 m (write k a b c e previous dst d)
    (∀ i : ℕ, i < d → (i < dst ∨ dst + (k+1) ≤ i) → R i = m i) ∧ view R dst (k+1)=encode (k+1) ans:=by
  rw [write,rows_append]
  exact ⟨fun i hi outside=>(copy_other _ _ _ _ _ outside).trans (core.1 i hi),
    (copy_value _ _ _ _ (.inr (dest.trans (beyond k d)))).trans core.2⟩

#print axioms printed_write
#print axioms value
#print axioms store
end Paper7.PermissionGaussianCellExecution
