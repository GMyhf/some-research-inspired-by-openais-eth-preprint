import Paper7.AlgebraPermissionTransferWordPower
import Paper7.AlgebraPermissionLucasPower
import Paper7.AlgebraPermissionLucasCoefficients

/-! Remove a power of a fixed odd factor from an actual input word.
The four matrix entries build the inverse at runtime; the subsequent
power loop reads that very word for every scalar multiplication. -/
namespace Paper7.PermissionLucasScale
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferFourRows PermissionLucasPower PermissionLucasCoefficients
open PermissionTransferCompute (eye)
def inverseAt (w base:Term k):=(output w base w).plus w
def begin_ (w base:Term k):=(output w base w).plus (w.times (.constant 4))
def result (w base n:Term k):=PermissionTransferWordPower.slotT w (begin_ w base) n
def stop (w base n:Term k):=(result w base n).plus w
def factor (a:ℤ) (w:ℕ):Word w:=(PermissionTransferFourPower.power eye (triangular a) w).b
def family (a:ℤ) (w x base n:Term k):Family k:=.seq (.seq (program (triangular a) w base w)
  (copyTemplate w x (begin_ w base))) (PermissionTransferWordPower.emit w (begin_ w base) (inverseAt w base) n)
theorem slot_eval (w a n:Term k) (v:Fin k→ℕ):
    (PermissionTransferWordPower.slotT w a n).eval v=PermissionTransferWordPower.slot (w.eval v) (a.eval v) (n.eval v):=by
  simp only [PermissionTransferWordPower.slotT,Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionTransferWordPower.slot]

theorem begun (w base:Term k) (v:Fin k→ℕ):base.eval v≤(output w base w).eval v:=by
  simp only [output,PermissionTransferFourPower.slotT,PermissionLucasPower.initial,factorAt,PermissionLucasPower.one,Term.plus,Term.eval,Bin.eval];omega

theorem later (w base n:Term k) (v:Fin k→ℕ):base.eval v≤(stop w base n).eval v:=by
  have first_:=begun w base v
  change _≤(PermissionTransferWordPower.slotT w (begin_ w base) n).eval v+w.eval v
  rw [slot_eval];unfold PermissionTransferWordPower.slot
  change _≤((output w base w).eval v+(w.times (.constant 4)).eval v)+_+_
  omega

theorem computed (a:ℤ) (w x base n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (y:Word (w.eval v))
    (fit:x.eval v+w.eval v≤base.eval v) (src:view m (x.eval v) (w.eval v)=encode (w.eval v) y):
    let t:=rows 0 m ((family a w x base n).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((result w base n).eval v) (w.eval v)=encode (w.eval v) (y*(factor a (w.eval v))^(n.eval v)):=by
  let W:=w.eval v;let b:=base.eval v;let z:=(output w base w).eval v;let f:=z+W;let start:=z+W*4
  let t:=rows 0 m ((program (triangular a) w base w).rows v)
  let s:=rows 0 t (copyRows W (x.eval v) start)
  have full:=PermissionLucasPower.computed (triangular a) w base w v m
  have old:∀i:ℕ,i<b → t i=m i:=full.1
  have reg:=full.2 0 1 (by decide) (by decide)
  change view t (z+W*1) W=encode W (factor a W) at reg
  rw [Nat.mul_one] at reg
  have lo:b≤z:=begun w base v
  have end_:f+W≤start:=by dsimp [f,start];omega
  have bs:b≤start:=lo.trans (Nat.le_add_right ..)
  have saved (i:ℕ) (hi:i<start):s i=t i:=copy_other _ _ _ _ _ (.inl hi)
  have vv:view s start W=encode W y:=(copy_value W (x.eval v) start t (.inl (fit.trans bs))).trans
    ((below_view m t b (x.eval v) W old fit).trans src)
  have fv:view s f W=encode W (factor a W):=(below_view t s start f W saved end_).trans reg
  have sc:=PermissionTransferWordPower.value W start f (n.eval v) s y _ end_ vv fv
  have be:(begin_ w base).eval v=start:=by change z+(w.times (.constant 4)).eval v=_;rw [Term.times_value];rfl
  have ie:(inverseAt w base).eval v=f:=rfl
  dsimp only
  simp only [family,Family.rows,copy_template,PermissionTransferWordPower.printed,result,slot_eval,be,ie,rows_append]
  exact ⟨fun i hi=>(sc.1 i (hi.trans_le (bs.trans (Nat.le_add_right ..)))).trans ((saved i (hi.trans_le bs)).trans (old i hi)),sc.2⟩

theorem cancels (a:ℤ) (odd:Odd a) (w n:ℕ) (y:Word w):
    ((a:Word w)^n*y)*(factor a w)^n=y:=by
  have inv:(a:Word w)*factor a w=1:=inverse_word a odd w
  rw [mul_right_comm,←mul_pow,inv,one_pow,one_mul]

#print axioms computed
#print axioms cancels
end Paper7.PermissionLucasScale
