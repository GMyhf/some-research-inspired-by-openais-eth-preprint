import Paper7.QuantumSignedComparison
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.WordMultiTapeFormulaYield

/-! All four signs are read from the actual finite-word output tape.
One more fixed Boolean formula writes precisely the algebraic sign
test at a real address, preserving the original integer inputs. -/
namespace Paper7.QuantumComparison
open QuantumSurd PermissionWordExpression PermissionDivisionSign FinitePrecision NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def invert (e:Formula k):Formula k:=.choose e (.fixed false) (.fixed true)
def answer (a b p q:Term k):Formula k:=.choose (.bit a)
  (.choose (.bit b) (.fixed false) (invert (.bit q)))
  (.choose (.bit b) (invert (.bit p)) (.fixed true))
theorem invert_ok {e:Formula k} {v:Fin k→ℕ} {m:ℤ→Bool} {dst:ℕ} {b:Bool} (h:e.Yields v m dst b):
    (invert e).Yields v m dst (!b):=by
  have z:=Formula.choose_yields _ _ _ h (Formula.fixed_yields false v m dst) (Formula.fixed_yields true v m dst)
  cases b <;>exact z
theorem answer_ok (a b p q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (u v' w z:Bool)
    (A:(Formula.bit a).Yields v m dst u) (B:(Formula.bit b).Yields v m dst v')
    (P:(Formula.bit p).Yields v m dst w) (Q:(Formula.bit q).Yields v m dst z):
    (answer a b p q).Yields v m dst (flags u v' w z):=
  Formula.choose_yields _ _ _ A (Formula.choose_yields _ _ _ B (Formula.fixed_yields _ _ _ _) (invert_ok Q))
    (Formula.choose_yields _ _ _ B (invert_ok P) (Formula.fixed_yields _ _ _ _))
def bit_ (h base:Term k):Term k:=base.plus (mag h)
def recipe (h:Term k) (key:Bool→Term k) (dst:Term k):Formula k:=
  answer (bit_ h (key false)) (bit_ h (key true)) (bit_ h (positiveBlock h key dst).address) (bit_ h (negativeBlock h key dst).address)
def slot (h:Term k) (key:Bool→Term k) (dst:Term k):Term k:=(negativeBlock h key dst).stop
def machine (h:Term k) (key:Bool→Term k) (dst:Term k):Family k:=
  .seq (program h key dst) ((recipe h key dst).source (slot h key dst))
theorem computed (h:Term k) (key:Bool→Term k) (dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Pair)
    (a_:x.a.natAbs≤2^(h.eval v)) (b_:x.b.natAbs≤2^(h.eval v))
    (fit:∀i,(key i).eval v+(width h).eval v≤dst.eval v)
    (seed:∀i,view m ((key i).eval v) ((width h).eval v)=encode ((width h).eval v) (data_ x i:Word ((width h).eval v))):
    let out:=rows 0 m ((machine h key dst).rows v)
    out ((slot h key dst).eval v)=QuantumSurd.nonneg x:=by
  let B:=positiveBlock h key dst;let C:=negativeBlock h key dst;let K:=magnitude (h.eval v)
  let m1:=rows 0 m ((program h key dst).rows v)
  have o:=produced h key dst v m x a_ b_ fit seed
  have b:=ordered (expression false) (width h) key dst v
  have c:=ordered (expression true) (width h) key B.stop v
  change dst.eval v≤B.address.eval v ∧ B.address.eval v+(K+1)≤B.stop.eval v at b
  change B.stop.eval v≤C.address.eval v ∧ C.address.eval v+(K+1)≤C.stop.eval v at c
  have s_ (i:Bool) (bound_:(data_ x i).natAbs≤2^h.eval v):
      (Formula.bit (bit_ h (key i))).Yields v m1 (C.stop.eval v) (neg (data_ x i)):=by
    have fi:(key i).eval v+(K+1)≤dst.eval v:=fit i
    have at_:m ((key i).eval v+K:ℕ)=neg (data_ x i):=PermissionGaussianSignedWord.memory_sign K _ m _ (source_bound _ _ bound_) (seed i)
    apply Formula.bit_yields
    · change (key i).eval v+K<C.stop.eval v;omega
    · exact (o.1 _ (show (key i).eval v+K<dst.eval v by omega)).trans at_
  have done := answer_ok _ _ _ _ v m1 (C.stop.eval v) _ _ _ _ (s_ false a_) (s_ true b_)
    (Formula.bit_yields (bit_ h B.address) v m1 (safe_:=show B.address.eval v+K<C.stop.eval v by omega) o.2.1)
    (Formula.bit_yields (bit_ h C.address) v m1 (safe_:=show C.address.eval v+K<C.stop.eval v by omega) o.2.2)
  simp only [machine,Family.rows,rows_append,Formula.compiled]
  exact (Expr.real _ m1 _ done.1).trans (done.2.trans (exact_ x))
#print axioms computed
end Paper7.QuantumComparison
