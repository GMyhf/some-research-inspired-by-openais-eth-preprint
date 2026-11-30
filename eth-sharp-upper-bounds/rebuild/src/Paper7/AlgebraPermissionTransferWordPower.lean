import Paper7.NativeBinaryWords
import Paper7.NativeBinaryMultiplyTemplate
import Paper7.WordMultiTapeUniformFamily

/-! In a scalar power loop the previous accumulator is an operand of
the next true word multiplier. Its result occupies an explicit slot
even at zero width or zero exponent. -/
namespace Paper7.PermissionTransferWordPower
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def slot (w a k:ℕ):=a+(w+3*w*w)*k
def slotT (w a k:Term u):=a.plus ((w.plus (((Term.constant 3).times w).times w)).times k)
def next_ (w a k:ℕ):acc (slot w a k+w) w w=slot w a (k+1):=by unfold slot acc;ring
def block (w a f k:ℕ):=mulRows w w (slot w a k) f (slot w a k+w) (slot w a (k+1)+w)
def code_ (w a f n:ℕ):List Row:=(List.range n).flatMap (block w a f)
def emit (w a f n:Term u):Family u:=let k:Term (u+1):=.var (Fin.last u);let cur:=slotT w.up a.up k
  .each n (mulTemplate w.up w.up cur f.up (cur.plus w.up) ((slotT w.up a.up (k.plus (.constant 1))).plus w.up))

theorem printed (w a f n:Term u) (p:Fin u→ℕ):(emit w a f n).rows p=code_ (w.eval p) (a.eval p) (f.eval p) (n.eval p):=by
  simp only [emit,Family.rows,mul_template,slotT,Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,
    extend,Fin.lastCases_last,code_]
  rfl

theorem value (w a f n:ℕ) (m:ℤ→Bool) (y x:Word w) (fit:f+w≤a)
    (src:view m a w=encode w y) (factor:view m f w=encode w x):
    let R:=rows 0 m (code_ w a f n)
    (∀j:ℕ,j<a+w → R j=m j) ∧ view R (slot w a n) w=encode w (y*x^n):=by
  induction n with
  | zero=>simpa [code_,rows,slot] using src
  | succ n ih=>
    let pre:=rows 0 m (code_ w a f n);let s:=slot w a n;let out:=slot w a (n+1)
    have before_:a≤s:=Nat.le_add_right ..
    have cap:acc (s+w) w w=out:=next_ ..
    have fk:f+w≤s+w:=by omega
    have keep (j:ℕ) (hj:j<a+w):pre j=m j:=ih.1 j hj
    have fv:view pre f w=encode w x:=(below_view m pre (a+w) f w keep (by omega)).trans factor
    have vv:=word_mul w s f (s+w) (out+w) pre (y*x^n) x le_rfl fk (by rw [cap]) ih.2 fv
    have seq:code_ w a f (n+1)=code_ w a f n++block w a f n:=by simp [code_,List.range_succ]
    rw [seq,rows_append]
    refine ⟨fun j hj=>(mul_old w w s f (s+w) (out+w) pre le_rfl fk (by rw [cap]) j (by change j<a+w at hj;omega)).trans (keep j hj),?_⟩
    rw [pow_succ,←mul_assoc]
    rw [cap] at vv
    exact vv

#print axioms printed
#print axioms value
end Paper7.PermissionTransferWordPower
