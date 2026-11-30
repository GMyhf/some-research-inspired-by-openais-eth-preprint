import Paper7.AlgebraPermissionDivisionSign
import Paper7.AlgebraPermissionDivisionPrinter

/-! Canonicalise the sign of a computed magnitude. A fresh zero word
is compared with all quotient bits, so zero always has sign false. -/
namespace Paper7.PermissionDivisionSignRows
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionBits PermissionDivisionSign

def cmp (w d:ℕ):=d+w
def flip (w d:ℕ):=cmp w d+3
def out (w d:ℕ):=cmp w d+4
def code_ (w a b q d:ℕ):List Row:=zeroRows w d++lessRows w d q (cmp w d)++
  [gate a b (flip w d) Bool.xor,gate (flip w d) (cmp w d) (out w d) (· && ·)]

def emit (w a b q d:Term k):Family k:=let c:=d.plus w
  .seq (zeroTemplate w d) (.seq (lessTemplate w d q c) (.seq
    (gateTemplate a b (c.plus (.constant 3)) Bool.xor)
    (gateTemplate (c.plus (.constant 3)) c (c.plus (.constant 4)) (· && ·))))

theorem printed (w a b q d:Term k) (v:Fin k→ℕ):
    (emit w a b q d).rows v=code_ (w.eval v) (a.eval v) (b.eval v) (q.eval v) (d.eval v):=by
  simp [emit,Family.rows,zero_template,less_template,gateTemplate,Term.plus,Term.eval,Bin.eval,
    cmp,flip,out,code_,gate,List.append_assoc]

theorem before (w a b q d:ℕ) (m:ℤ→Bool) (hq:q+w≤d) (j:ℕ) (hj:j<d):
    rows 0 m (code_ w a b q d) j=m j:=by
  simp only [code_,rows_append,rows]
  simp (disch:=omega) [gate_value,cmp,flip,out,if_neg]
  rw [less_old w d q (d+w) _ le_rfl (by omega) j (by omega)]
  exact map_old _ _ _ _ _ m j hj

theorem value (w a b q d z:ℕ) (m:ℤ→Bool) (ha:a<d) (hb:b<d) (hq:q+w≤d) (zw:z<2^w)
    (qv:view m q w=BitStream.low w z []):
    rows 0 m (code_ w a b q d) (out w d)=signBit (m a) (m b) (decide (0<z)):=by
  let t:=rows 0 m (zeroRows w d)
  let r:=rows 0 t (lessRows w d q (cmp w d))
  have old₁ (j:ℕ) (hj:j<d):t j=m j:=map_old _ _ _ _ _ _ j hj
  have old₂ (j:ℕ) (hj:j<d):r j=m j:=(less_old w d q (cmp w d) t le_rfl (by unfold cmp;omega) j
    (by unfold cmp;omega)).trans (old₁ j hj)
  have field:view t q w=BitStream.low w z []:=(below_view m t d q w old₁ hq).trans qv
  have test:r (cmp w d)=decide (0<z):=less_value w d q (cmp w d) 0 z t le_rfl
    (by unfold cmp;omega) (Nat.two_pow_pos _) zw (zero_value w d m) field
  simp only [code_,rows_append,rows]
  change writeRow 0 (writeRow 0 r (gate a b (flip w d) Bool.xor))
    (gate (flip w d) (cmp w d) (out w d) (· && ·)) (out w d)=_
  have ne_:(cmp w d:ℤ)≠flip w d:=by unfold flip;omega
  simp [gate_value,ne_,old₂ a ha,old₂ b hb,test,signBit]

#print axioms before
#print axioms value
end Paper7.PermissionDivisionSignRows
