import Paper7.NativeHermitePackedHorner
import Paper7.NativeBinaryCopy

namespace Paper7.NativeHermiteMachine
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def multiplyOut (w base:Term k):Term k:=accTerm base w w
def pairWriter (w left right den base:Term k):Family k:=
  let out:=multiplyOut w base
  .seq (mulTemplate w w left right base (out.plus w))
    (copyTemplate w den (out.plus w))

theorem pair_written (w left right den base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y z:ℤ)
    (xl:left.eval v+w.eval v≤base.eval v) (yl:right.eval v+w.eval v≤base.eval v) (zl:den.eval v+w.eval v≤base.eval v)
    (a:view m (left.eval v) (w.eval v)=encode _ (x:Word (w.eval v)))
    (b:view m (right.eval v) (w.eval v)=encode _ (y:Word (w.eval v)))
    (c:view m (den.eval v) (w.eval v)=encode _ (z:Word (w.eval v))):
    let out:=rows 0 m ((pairWriter w left right den base).rows v)
    view out ((multiplyOut w base).eval v) (w.eval v+w.eval v)=encode _ ((x*y:ℤ):Word (w.eval v))++encode _ (z:Word (w.eval v)):=by
  let W:=w.eval v;let d:=base.eval v;let t:=acc d W W
  have at_:(multiplyOut w base).eval v=t:=acc_term .. 
  have reach:d≤t:=Nat.le_add_right .. 
  let u:=rows 0 m (mulRows W W (left.eval v) (right.eval v) d (t+W))
  have sz:acc d W W+W≤t+W:=le_rfl
  have first:view u t W=encode W ((x:Word W)*(y:Word W)):=word_mul W _ _ _ _ m _ _ xl yl sz a b
  have saved (j:ℕ) (hj:j<d):u j=m j:=mul_old W W _ _ d (t+W) m xl yl sz j hj
  have z0:view u (den.eval v) W=encode W (z:Word W):=(below_view m u d _ W saved zl).trans c
  have last_:=copy_value W (den.eval v) (t+W) u (Or.inl (zl.trans (reach.trans (Nat.le_add_right ..))))
  have times_:view (rows 0 u (copyRows W (den.eval v) (t+W))) t W=encode W ((x*y:ℤ):Word W):=by
    rw [Int.cast_mul]
    exact (below_view u _ (t+W) t W (fun j hj=>copy_other _ _ _ _ _ (Or.inl hj)) le_rfl).trans first
  simp only [pairWriter,Family.rows,rows_append,mul_template,copy_template,Term.plus,Term.eval,Bin.eval,at_,view_append]
  exact congrArg₂ List.append times_ (last_.trans z0)
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.pair_written
