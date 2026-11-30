import Paper7.QuantumDyadicNumerators

/-! One endpoint test, executed to completion, preserves the entire
earlier memory, so the two endpoint tests use exactly the same measured
probability pair and fair prefix. -/
namespace Paper7.QuantumTrialProgram
open QuantumSurd QuantumComparison PermissionWordExpression FinitePrecision NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def endData (h t d:Term k):Term k:=(d.plus (width (heightT h t))).plus (width (heightT h t))
def flagAt (h t d:Term k):Term k:=slot (heightT h t) (answerKey h t d) (endData h t d)
def branchProgram (rev:Bool) (h t:Term k) (key:Source→Term k) (d:Term k):Family k:=
  .seq (block rev h t key d) (machine (heightT h t) (answerKey h t d) (endData h t d))
theorem slot_later (h:Term k) (key:Bool→Term k) (d:Term k) (v:Fin k→ℕ):d.eval v≤(slot h key d).eval v:=by
  have a:=ordered (expression false) (width h) key d v
  have b:=ordered (expression true) (width h) key (positiveBlock h key d).stop v
  change d.eval v≤(positiveBlock h key d).address.eval v ∧ (positiveBlock h key d).address.eval v+(width h).eval v≤(positiveBlock h key d).stop.eval v at a
  change (positiveBlock h key d).stop.eval v≤(negativeBlock h key d).address.eval v ∧ (negativeBlock h key d).address.eval v+(width h).eval v≤(slot h key d).eval v at b
  omega
theorem prefix_ (h:Term k) (key:Bool→Term k) (d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Pair)
    (a_:x.a.natAbs≤2^(h.eval v)) (b_:x.b.natAbs≤2^(h.eval v)) (fit:∀i,(key i).eval v+(width h).eval v≤d.eval v)
    (seed:∀i,view m ((key i).eval v) ((width h).eval v)=encode ((width h).eval v) (data_ x i:Word ((width h).eval v))):
    ∀j:ℕ,j<d.eval v→ rows 0 m ((machine h key d).rows v) j=m j:=by
  intro j hj
  have ar:=produced h key d v m x a_ b_ fit seed
  simp only [QuantumComparison.machine,Family.rows,rows_append,Formula.compiled]
  exact (Flat.unchanged _ _ _ (Expr.writes _ _) j (hj.trans_le (slot_later h key d v))).trans (ar.1 j hj)
theorem computed_branch (rev:Bool) (h t:Term k) (key:Source→Term k) (d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p a:Pair) (j:ℕ)
    (ran:j<2^t.eval v) (P:∀b,(data_ p b).natAbs≤2^h.eval v) (A:∀b,(data_ a b).natAbs≤2^h.eval v)
    (fit:∀i,(key i).eval v+(width (heightT h t)).eval v≤d.eval v)
    (seed:∀i,view m ((key i).eval v) ((width (heightT h t)).eval v)=encode ((width (heightT h t)).eval v)
     (input p a (t.eval v) j i:Word ((width (heightT h t)).eval v))):
    let out:=rows 0 m ((branchProgram rev h t key d).rows v)
    (∀i:ℕ,i<d.eval v→ out i=m i) ∧ out ((flagAt h t d).eval v)=nonneg (result rev p a (t.eval v) j):=by
  let X:=result rev p a (t.eval v) j;let K:=heightT h t;let W:=width K
  let m1:=rows 0 m ((block rev h t key d).rows v)
  have s:=block_ rev h t key d v m p a j fit seed
  have f (b:Bool):(answerKey h t d b).eval v+W.eval v≤(endData h t d).eval v:=by
    cases b
    · change d.eval v+W.eval v≤d.eval v+W.eval v+W.eval v;omega
    · exact le_rfl
  have smallA:X.a.natAbs≤2^K.eval v:=small rev false p a (t.eval v) j (h.eval v) ran P A
  have smallB:X.b.natAbs≤2^K.eval v:=small rev true p a (t.eval v) j (h.eval v) ran P A
  have old:=prefix_ K (answerKey h t d) (endData h t d) v m1 X smallA smallB f s.2
  have bit_:=QuantumComparison.computed K (answerKey h t d) (endData h t d) v m1 X smallA smallB f s.2
  simp only [branchProgram,Family.rows,rows_append]
  refine ⟨fun i hi=>(old i ?_).trans (s.1 i hi),bit_⟩
  change i<d.eval v+W.eval v+W.eval v;omega
def next (h t d:Term k):Term k:=(flagAt h t d).plus (.constant 1)
def dual (h t:Term k) (key:Source→Term k) (d:Term k):Family k:=
  .seq (branchProgram false h t key d) (branchProgram true h t key (next h t d))
theorem both (h t:Term k) (key:Source→Term k) (d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p a:Pair) (j:ℕ)
    (ran:j<2^t.eval v) (P:∀b,(data_ p b).natAbs≤2^h.eval v) (A:∀b,(data_ a b).natAbs≤2^h.eval v)
    (fit:∀i,(key i).eval v+(width (heightT h t)).eval v≤d.eval v)
    (seed:∀i,view m ((key i).eval v) ((width (heightT h t)).eval v)=encode ((width (heightT h t)).eval v)
     (input p a (t.eval v) j i:Word ((width (heightT h t)).eval v))):
    let out:=rows 0 m ((dual h t key d).rows v)
    (∀i:ℕ,i<d.eval v→ out i=m i) ∧ out ((flagAt h t d).eval v)=compare (scale (j+1) p) (scale (2^t.eval v) a) ∧
      out ((flagAt h t (next h t d)).eval v)=compare (scale (2^t.eval v) a) (scale j p):=by
  let m1:=rows 0 m ((branchProgram false h t key d).rows v)
  have a0:=computed_branch false h t key d v m p a j ran P A fit seed
  have later:=slot_later (heightT h t) (answerKey h t d) (endData h t d) v
  change d.eval v+(width (heightT h t)).eval v+(width (heightT h t)).eval v≤(flagAt h t d).eval v at later
  have next_:(next h t d).eval v=(flagAt h t d).eval v+1:=rfl
  have ge:d.eval v≤(next h t d).eval v:=by omega
  have a1:=computed_branch true h t key (next h t d) v m1 p a j ran P A (fun i=>(fit i).trans ge)
    (fun i=>(below_view m m1 _ _ _ a0.1 (fit i)).trans (seed i))
  simp only [dual,Family.rows,rows_append]
  exact ⟨fun i hi=>(a1.1 i (hi.trans_le ge)).trans (a0.1 i hi),(a1.1 _ (by omega)).trans a0.2,a1.2⟩
#print axioms both
end Paper7.QuantumTrialProgram
