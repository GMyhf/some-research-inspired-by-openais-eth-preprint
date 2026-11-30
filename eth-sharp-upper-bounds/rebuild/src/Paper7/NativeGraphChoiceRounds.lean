import Paper7.NativeGraphLeastLabel

/-! A single round performs every candidate's trial, reads the true
scores, and appends the unique minimizing word to the working tape.
All predecessor assignments remain accessible to subsequent rounds. -/
namespace Paper7.NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public
open PermissionBareRecordRelation PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

def oneRound (words n b:Term k) (p:Rel (k+2)):Family k:=
  let after:=block b n words
  .seq (sweep words n b b p) (fill words after after (chosen b.up n.up words.up index))

theorem round_run (words n b:Term k) (p:Rel (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (hp:0<words.eval v):
    let score:=fun w=>rank (observes p v m (b.eval v) w) (n.eval v)
    let out:=rows 0 m ((oneRound words n b p).rows v)
    agree (b.eval v) out m ∧ ∀w:Fin (words.eval v),
      out (slot (b.eval v) (n.eval v) (words.eval v)+w.val:ℕ)=decide (w=winner (words.eval v) hp score):=by
  let B:=b.eval v;let W:=words.eval v;let N:=n.eval v
  let output:=block b n words;let Z:=slot B N W
  have at_:output.eval v=Z:=at_block ..
  let mid:=rows 0 m ((sweep words n b b p).rows v)
  let score:=fun c=>rank (observes p v m B c) N
  obtain ⟨old,table_⟩:=swept words n b b p v m le_rfl
  have bounded (c:ℕ):score c≤N:=by
    unfold score rank;rw [PermissionExposedCountShift.count_sum]
    calc _≤∑_j:Fin N,1:=Finset.sum_le_sum (fun j _=>Bool.toNat_le (observes p v m B c j.val))
         _=N:=by simp
  let test_:=chosen b.up n.up words.up index
  obtain ⟨prior,bits⟩:=filled words output output test_ v mid le_rfl
  have safe:B≤Z:=Nat.le_add_right ..
  dsimp only
  simp only [oneRound,Family.rows,rows_append]
  refine ⟨fun j hj=>(prior j (hj.trans_le (at_ ▸ safe))).trans (old _ hj),?_⟩
  intro w
  have reads:=chosen_ b.up n.up words.up index (extend v w.val) mid Z score
  simp only [Term.lifted,index_value] at reads
  have literal:test_.holds (extend v w.val) mid Z↔w=winner W hp score:=
    (reads table_ w.isLt (fun j _=>bounded j) le_rfl).trans (unique_best score hp w)
  have bit:=bits w.val w.isLt
  rw [at_] at bit
  exact bit.trans (by apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using literal)

end Paper7.NativeGraphCounter
#print axioms Paper7.NativeGraphCounter.round_run
