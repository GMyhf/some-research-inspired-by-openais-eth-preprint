import Paper7.NormalBarrierTracePhysicalCleanProduct

/-! Each diagonal column of the absolute trace is generated from the real
monomial basis word. Multiplication reads the actual modulus and operand,
and the last gate folds the observed diagonal coefficient into a parity. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

def diagonalWord (n q a i base:Term k):Family k:=
  .seq (NativeGraphCounter.fill n base base (.pure_ (.eq index i.up)))
    (clean n q a base (base.plus n))
def diagonalAddress (n base:Term k):=resultAddress n (base.plus n)
theorem diagonal_word (n q a i base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (modulus x:Row (d+1)) (j:Fin (d+1)) (N:n.eval v=d+1) (I:i.eval v=j.val)
    (room:q.eval v+(d+1)≤base.eval v ∧ a.eval v+(d+1)≤base.eval v)
    (mod_:Encodes m (q.eval v) modulus) (given:Encodes m (a.eval v) x):
    let out:=rows 0 m ((diagonalWord n q a i base).rows v)
    agree (base.eval v) out m ∧ Encodes out ((diagonalAddress n base).eval v) (multiply modulus x (packed (unit j))).1:=by
  let init:=NativeGraphCounter.fill n base base (.pure_ (.eq index i.up))
  let z:=rows 0 m (init.rows v)
  have first:=unit_fill n i base v m j N I
  have X:Encodes z (a.eval v) x:=fun u=>(first.1 _ (by have h:=u.isLt;omega)).trans (given u)
  have M:Encodes z (q.eval v) modulus:=fun u=>(first.1 _ (by have h:=u.isLt;omega)).trans (mod_ u)
  have got:=clean_product n q a base (base.plus n) v z modulus x (packed (unit j)) N
    (by change q.eval v+(d+1)≤base.eval v+n.eval v ∧ a.eval v+(d+1)≤base.eval v+n.eval v ∧ base.eval v+(d+1)≤base.eval v+n.eval v;omega) M X first.2
  simp only [diagonalWord,Family.rows,rows_append]
  exact ⟨fun u h=>(got.1 u (by change u<base.eval v+n.eval v;omega)).trans (first.1 u h),got.2⟩

def diagonal (m a:Row (d+1)) (j:ℕ):F:=if h:j<d+1 then entry (multiply m a (packed (unit (⟨j,h⟩:Fin (d+1))))).1 ⟨j,h⟩ else 0
def partialTrace (m a:Row (d+1)) (j:ℕ):F:=∑i∈Finset.range j,diagonal m a i

theorem full_trace (m a:Row (d+1)):partialTrace m a (d+1)=Algebra.trace F (AdjoinRoot (divisor m)) (decode m a):=by
  rw [Algebra.trace_eq_matrix_trace (wordBasis m)]
  simp only [Matrix.trace,Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul]
  rw [partialTrace,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro i _
  rw [diagonal,dif_pos i.isLt,basis_unit,←(multiply_exact m a (packed (unit i))).1,basis_coord]

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.diagonal_word
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.full_trace

