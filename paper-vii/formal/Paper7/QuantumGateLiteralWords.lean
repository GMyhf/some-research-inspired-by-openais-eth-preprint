import Paper7.QuantumMatrixArray
import Paper7.AlgebraPermissionTransferLiteral
import Paper7.AlgebraPermissionExposedRankSeed

/-! The finitely many signed coefficients of each source gate are
physically generated from one written unit word. Earlier cells remain
available to the accumulating chronological matrix pass. -/
namespace Paper7.QuantumGateLiterals
open QuantumCyclotomic QuantumSegments QuantumMatrixProgram QuantumPolynomial
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def bank (numbers:ℕ→ℤ) (w u d:Term k):ℕ→Family k
  | 0=>.empty
  | t+1=>let dest:=off d w t
    .seq (bank numbers w u d t) (PermissionTransferLiteral.emit (numbers t) w u dest (dest.plus w))
theorem bank_ (f:ℕ→ℤ) (w u d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (one_:view m (u.eval v) (w.eval v)=encode (w.eval v) 1) (room:u.eval v+w.eval v≤d.eval v) (n:ℕ):
    let out:=rows 0 m ((bank f w u d n).rows v)
    agree (d.eval v) out m ∧ ∀j<n,view out ((off d w j).eval v) (w.eval v)=encode (w.eval v) (f j:FinitePrecision.Word (w.eval v)):=by
  induction n with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ t ih=>
    let q:=rows 0 m ((bank f w u d t).rows v)
    let a:=(off d w t).eval v
    have hi:d.eval v≤a:=Nat.le_add_right .. 
    have seed:view q (u.eval v) (w.eval v)=encode _ 1:=(below_view m q _ _ _ ih.1 room).trans one_
    obtain ⟨saved,result⟩:=PermissionTransferLiteral.value (f t) (w.eval v) (u.eval v) a (a+w.eval v) q seed (by omega) le_rfl
    simp only [bank,Family.rows,rows_append,PermissionTransferLiteral.printed,Term.plus,Term.eval,Bin.eval]
    refine ⟨fun j hj=>(saved j (hj.trans_le hi)).trans (ih.1 j hj),?_⟩;intro j hj
    by_cases eq:j=t
    · subst j;exact result
    · have earlier:j<t:=by omega
      have lt:(off d w j).eval v+w.eval v≤a:=by
        simp only [a,off,Term.plus,Term.eval,Bin.eval,Term.times_value]
        have ord:=Nat.mul_le_mul_right (w.eval v) earlier;rw [Nat.succ_mul] at ord;omega
      exact (below_view q _ _ _ _ saved lt).trans (ih.2 j earlier)
theorem actual_one (w d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((PermissionExposedRankSeed.unit_ w d).rows v)
    agree (d.eval v) out m ∧ view out (d.eval v) (w.eval v)=encode (w.eval v) 1:=by
  obtain ⟨bits,safe⟩:=PermissionExposedRankSeed.bits w d v m
  refine ⟨safe,?_⟩;rw [show (1:FinitePrecision.Word (w.eval v))=((1:ℕ):FinitePrecision.Word (w.eval v)) from (Nat.cast_one).symm,encode_cast]
  exact (low_at ..).mpr (fun j=>bits j j.isLt)
def generate (f:ℕ→ℤ) (w d:Term k) (n:ℕ):Family k:=.seq (PermissionExposedRankSeed.unit_ w d) (bank f w d (d.plus w) n)
theorem generated (f:ℕ→ℤ) (w d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ):
    let out:=rows 0 m ((generate f w d n).rows v)
    agree (d.eval v) out m ∧ ∀j<n,view out ((off (d.plus w) w j).eval v) (w.eval v)=encode (w.eval v) (f j:FinitePrecision.Word (w.eval v)):=by
  obtain ⟨keep,one_⟩:=actual_one w d v m
  obtain ⟨safe,words⟩:=bank_ f w d (d.plus w) v _ one_ le_rfl n
  simp only [generate,Family.rows,rows_append];exact ⟨fun j hj=>(safe j (hj.trans_le (Nat.le_add_right ..))).trans (keep j hj),words⟩
#print axioms generated
end Paper7.QuantumGateLiterals
