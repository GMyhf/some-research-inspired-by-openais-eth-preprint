import Paper7.AlgebraPermissionLucasWords
import Paper7.AlgebraPermissionLucasScale

/-! Form the exact Lucas factor power on the original signed solver
word while retaining the true modulus from the same companion
matrix, ready for the restoring division that follows. -/
namespace Paper7.PermissionLucasProduct
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferFourRows PermissionLucasCoefficients PermissionTransferCompute PermissionUniversalPath

def mpos (w base d:Term k):=(PermissionLucasPower.output w base d).plus (w.times (.constant 2))
def fpos (w base d:Term k):=(PermissionLucasPower.output w base d).plus (w.times (.constant 3))
def begin_ (w base d:Term k):=(PermissionLucasPower.output w base d).plus (w.times (.constant 4))
def output (w base d h:Term k):=PermissionTransferWordPower.slotT w (begin_ w base d) h
def stop (w base d h:Term k):=(output w base d h).plus w
def family (w a base d h:Term k):Family k:=.seq (.seq (PermissionLucasPower.program companion w base d)
  (copyTemplate w a (begin_ w base d))) (PermissionTransferWordPower.emit w (begin_ w base d) (fpos w base d) h)

theorem ordered (w base d h:Term k) (v:Fin k→ℕ):
    base.eval v≤(mpos w base d).eval v ∧ (mpos w base d).eval v+w.eval v≤(output w base d h).eval v:=by
  have first_:base.eval v≤(PermissionLucasPower.output w base d).eval v:=by
    simp only [PermissionLucasPower.output,PermissionTransferFourPower.slotT,PermissionLucasPower.initial,PermissionLucasPower.factorAt,
      PermissionLucasPower.one,Term.plus,Term.eval,Bin.eval];omega
  rw [output,PermissionLucasScale.slot_eval]
  simp only [mpos,begin_,Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionTransferWordPower.slot]
  omega

theorem computed (w a base d h:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (y:ℤ)
    (fit:a.eval v+w.eval v≤base.eval v) (src:NativeBinary.view m (a.eval v) (w.eval v)=encode (w.eval v) (y:Word (w.eval v))):
    let t:=rows 0 m ((family w a base d h).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧
    NativeBinary.view t ((mpos w base d).eval v) (w.eval v)=encode (w.eval v) ((seq (d.eval v)).1:Word (w.eval v)) ∧
    NativeBinary.view t ((output w base d h).eval v) (w.eval v)=encode (w.eval v) ((y*(-(seq (d.eval v)).2)^(h.eval v):ℤ):Word (w.eval v)):=by
  let W:=w.eval v;let D:=d.eval v;let H:=h.eval v;let b:=base.eval v;let z:=(PermissionLucasPower.output w base d).eval v
  let M:=z+W*2;let f:=z+W*3;let s:=z+W*4
  let t:=rows 0 m ((PermissionLucasPower.program companion w base d).rows v)
  let g:=rows 0 t (copyRows W (a.eval v) s)
  have full:=PermissionLucasPower.computed companion w base d v m
  have old:∀i:ℕ,i<b → t i=m i:=full.1
  have mval:=full.2 1 0 (by decide) (by decide)
  have fval:=full.2 1 1 (by decide) (by decide)
  change NativeBinary.view t M W=encode W ((PermissionTransferFourPower.power eye companion D).c:Word W) at mval
  change NativeBinary.view t f W=encode W ((PermissionTransferFourPower.power eye companion D).d:Word W) at fval
  rw [(lucas D).1] at mval
  rw [(lucas D).2] at fval
  have me:(mpos w base d).eval v=M:=by change z+(w.times (.constant 2)).eval v=_;rw [Term.times_value];rfl
  have fe:(fpos w base d).eval v=f:=by change z+(w.times (.constant 3)).eval v=_;rw [Term.times_value];rfl
  have se:(begin_ w base d).eval v=s:=by change z+(w.times (.constant 4)).eval v=_;rw [Term.times_value];rfl
  have low:b≤M:=me ▸ (ordered w base d h v).1
  have mf:M+W≤s:=by dsimp [M,s];omega
  have ff:f+W≤s:=by dsimp [f,s];omega
  have bs:b≤s:=by omega
  have saved (i:ℕ) (hi:i<s):g i=t i:=copy_other _ _ _ _ _ (.inl hi)
  have iv:NativeBinary.view g s W=encode W (y:Word W):=(copy_value W (a.eval v) s t (.inl (fit.trans bs))).trans
    ((below_view m t b (a.eval v) W old fit).trans src)
  have fv:NativeBinary.view g f W=encode W ((-(seq D).2:ℤ):Word W):=(below_view t g s f W saved ff).trans fval
  have run:=PermissionTransferWordPower.value W s f H g (y:Word W) ((-(seq D).2:ℤ):Word W) ff iv fv
  have mod_:NativeBinary.view g M W=encode W ((seq D).1:Word W):=(below_view t g s M W saved mf).trans mval
  have rmod:=(below_view g _ (s+W) M W run.1 (by omega)).trans mod_
  dsimp only;simp only [family,Family.rows,copy_template,PermissionTransferWordPower.printed,output,PermissionLucasScale.slot_eval,me,fe,se,rows_append]
  refine ⟨fun i hi=>(run.1 i (hi.trans_le (bs.trans (Nat.le_add_right ..)))).trans ((saved i (hi.trans_le bs)).trans (old i hi)),rmod,?_⟩
  simpa only [Int.cast_mul,Int.cast_pow] using run.2

#print axioms computed
end Paper7.PermissionLucasProduct
