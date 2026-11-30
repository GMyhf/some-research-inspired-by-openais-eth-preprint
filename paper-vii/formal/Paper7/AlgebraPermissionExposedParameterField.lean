import Paper7.AlgebraPermissionExposedMeasuredWidth
import Paper7.AlgebraPermissionExposedRecordScan
import Paper7.NativePublicBinaryField

/-! A uniquely measured bounded source parameter is first written to
a real binary field. A protected copy then dispatches an arbitrary
continuation, including one that overwrites the whole old field. -/
namespace Paper7.PermissionExposedParameterField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
  PermissionExposedParameterScan PermissionExposedWriting PermissionExposedLinkBlocks NativeBinary CircuitEncoding.Code

theorem field_reverse (w x:ℕ) (fit:x<2^w):field w x=(BitStream.low w x []).reverse:=by
  rw [CircuitEncoding.Code.field,low_digits,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn;funext j
  rw [UniversalGenerator.digits_bit w x fit j]
  apply congrArg (Nat.testBit x);change w-1-j.val=w-(j.val+1);omega

def size (N:Term d):=N.plus (.constant 1)
def limit (N dst:Term d):=dst.plus (size N)
def writer (N dst:Term d):Family (d+1):=PermissionExposedWriteField.write (size N).up (idx d) dst.up (limit N dst).up
def capture (N dst:Term d) (pred:Term (d+1)→Family (d+1)):Family d:=code (writer N dst) (size N) (limit N dst) pred
def program (F:Family (d+1)) (N dst live:Term d) (pred:Term (d+1)→Family (d+1)):Family d:=
  .seq (capture N dst pred) (NativeFieldChoice.code F N (size N) dst live)

theorem field_at (N dst:Term d) (pred:Term (d+1)→Family (d+1)) (v:Fin d→ℕ) (m:ℤ→Bool) (K x:ℕ)
    (top:K≤dst.eval v) (inside:x≤N.eval v)
    (key:∀j<(size N).eval v,Works K (pred (flag (writer N dst) (size N) (limit N dst)).up)
      (flag (writer N dst) (size N) (limit N dst)).up (extend v j) m (decide (x=j))):
    let q:=rows 0 m ((capture N dst pred).rows v)
    agree (dst.eval v) q m ∧ view q (dst.eval v) (N.eval v+1)=(BitStream.low (N.eval v+1) x []).reverse:=by
  let z:=extend v x;let L:=N.eval v+1;let a:=dst.eval v
  have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
  have nn:(size N).eval v=L:=rfl
  have maximum:(limit N dst).eval v=a+L:=rfl
  have pow:x<2^L:=(Nat.lt_succ_of_le inside).trans (Nat.lt_two_pow_self)
  have write_:=PermissionExposedWriting.field_ (size N).up (idx d) dst.up (limit N dst).up z m
    (by rw [lv,lv,lv,maximum,nn]) (by rw [idx_eval,lv,nn];exact pow)
  have actual:Writes ((limit N dst).eval v) a (field L x) m (rows 0 m ((writer N dst).rows z)):=by
    have j:(idx d).eval z=x:=idx_eval ..
    simpa only [lv,nn,j] using write_
  have got:=PermissionExposedRecordScan.writes (writer N dst) (size N) (limit N dst) pred v m K x a (field L x)
    (Nat.lt_succ_of_le inside) top (by rw [field_length,maximum]) key actual
  dsimp only
  constructor
  · intro i hi;exact got.2 _ (by rw [maximum];change i<a at hi;omega) (Or.inl hi)
  · have eq:=got.1;rw [field_length,field_reverse L x pow] at eq;exact eq

theorem run (F:Family (d+1)) (N dst live:Term d) (pred:Term (d+1)→Family (d+1)) (v:Fin d→ℕ) (m:ℤ→Bool) (K x:ℕ)
    (top:K≤dst.eval v) (inside:x≤N.eval v)
    (key:∀j<(size N).eval v,Works K (pred (flag (writer N dst) (size N) (limit N dst)).up)
      (flag (writer N dst) (size N) (limit N dst)).up (extend v j) m (decide (x=j))):
    let q:=rows 0 m ((capture N dst pred).rows v)
    agree (dst.eval v) q m ∧ agree (live.eval v+1) (rows 0 m ((program F N dst live pred).rows v))
      (rows 0 q (F.rows (extend v x))):=by
  obtain ⟨kept,field_⟩:=field_at N dst pred v m K x top inside key
  dsimp only;refine ⟨kept,?_⟩
  simp only [program,Family.rows,rows_append]
  have eq:=NativeFieldChoice.value F N (size N) dst live v x _ Nat.lt_two_pow_self.le (Nat.lt_succ_of_le inside) field_
  have upper:=NativeFieldChoice.live_bound F (size N) live v
  exact fun i hi=>eq i (by omega)

#print axioms run
end Paper7.PermissionExposedParameterField
