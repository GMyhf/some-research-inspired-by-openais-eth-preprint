import Paper7.AlgebraPermissionExposedSolverAddress
import Paper7.AlgebraPermissionTransferUnsignedResize
import Paper7.WordMultiTapeFamilyWindow

/-! Execute all Cramer eliminations in a suffix following the original
formula, resize the exact nonnegative answer to n+1 bits, and place
its complete word before that same original file. -/
namespace Paper7.PermissionExposedReplyPrefix
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionTransferTables PermissionTransferPublicSchedule PermissionExposedSolverAddress
open scoped Matrix

def args (h c:Term d):Fin 2→Term d:=![h,c]
def solver:Family 2:=PermissionTransferPublicSchedule.body (.var 0) (.var 1)
def body (h c base w:Term d):Family d:=let pw:=wT h c;let a:=base.plus (outT h c);let dst:=a.plus pw
  .seq (Family.Window.place solver (args h c) base)
    (.seq (PermissionTransferUnsignedResize.emit pw w a dst) (copyTemplate w dst (.constant 0)))
def whole (h base w:Term d):Family d:=colsT h (body h.up (.var (Fin.last d)) base.up w.up)

theorem window (m a:ℤ→Bool) (base at_ w:ℕ) (same:∀i:ℕ,m (base+i:ℕ)=a i):
    view m (base+at_) w=view a at_ w:=by
  simp only [view_ofFn];apply congrArg List.ofFn;funext j;rw [Nat.add_assoc,same]

theorem width_ (h count:ℕ) (bounded:count≤2^h):count<2^w_ h:=by
  have hi:=PermissionTransferReadBudget.determinant_bits h
  have hp:h<w_ h:=by unfold w_;omega
  exact bounded.trans_lt (Nat.pow_lt_pow_right (by decide) hp)

theorem run (h c base w:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (count:ℕ) (Y:ℕ→ℤ)
    (cols:c.eval v=ncol (h.eval v)) (before:w.eval v≤base.eval v) (bound:count≤2^(h.eval v))
    (relation:PermissionTransferCombined.sum_ (nrow (h.eval v)) (ncol (h.eval v)) (PermissionTransferGramOriginal.row_ (h.eval v))
      (PermissionTransferGramOriginal.target (h.eval v)) Y=PermissionTransferCramer.den (h.eval v)*(count:ℤ))
    (input:∀i<nrow (h.eval v),view m (base.eval v+w_ (h.eval v)*i) (w_ (h.eval v))=encode (w_ (h.eval v)) (Y i:Word (w_ (h.eval v)))):
    let out:=rows 0 m ((body h c base w).rows v)
    view out 0 (w.eval v)=BitStream.low (w.eval v) count [] ∧
      ∀i:ℕ,w.eval v ≤ i → i < base.eval v → out i=m i:=by
  let S:=base.eval v;let H:=h.eval v;let W:=w_ H
  let a:=S+output H;let t:=a+W
  let mem_ :=fun i:ℤ=>m ((S:ℤ)+i)
  let run_:=rows 0 m ((Family.Window.place solver (args h c) base).rows v)
  have initial (i:ℕ):m (S+i:ℕ)=mem_ i:=by simp only [mem_,Nat.cast_add]
  have placed:=Family.Window.run_exact solver (args h c) base v m mem_ initial
  have z:solver.rows (Family.Window.args (args h c) v)=PermissionTransferPublicSchedule.code_ H:=
    body_rows (.var 0) (.var 1) _ cols
  rw [z] at placed
  have raw:=PermissionTransferPublicRun.result H count Y mem_ bound relation (by
    intro i hi;exact (window m mem_ S (W*i) W initial).symm.trans (input i hi))
  have at_:view run_ a W=BitStream.low W count []:=by
    rw [show a=S+output H from rfl,window _ _ S (output H) W placed.1,raw,encode_cast]
  let R:=rows 0 run_ (PermissionTransferUnsignedResize.code_ W (w.eval v) a t)
  obtain ⟨keep,word⟩:=PermissionTransferUnsignedResize.value W (w.eval v) a t run_ count (width_ H count bound) le_rfl at_
  have wv:((wT h c).eval v)=W:=width h c v cols
  have av:(base.plus (outT h c)).eval v=a:=by change base.eval v+(outT h c).eval v=a;rw [address h c v cols]
  have tv:((base.plus (outT h c)).plus (wT h c)).eval v=t:=by change (base.plus (outT h c)).eval v+(wT h c).eval v=t;rw [av,wv]
  have far_:S≤t:=by unfold t a;omega
  simp only [body,Family.rows,rows_append,PermissionTransferUnsignedResize.printed,copy_template,wv,av,tv,Term.eval]
  refine ⟨(copy_value (w.eval v) t 0 R (.inr (by omega))).trans word,?_⟩
  intro i hi small
  exact (copy_other (w.eval v) t 0 i R (.inr (by omega))).trans ((keep i (small.trans_le far_)).trans (placed.2 i small))

#print axioms run
end Paper7.PermissionExposedReplyPrefix
