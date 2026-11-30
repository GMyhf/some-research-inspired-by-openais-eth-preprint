import Paper7.CircuitLanguageExactWidthCNFPrintFields
import Paper7.PermissionFixedPhaseCycle
import Paper7.PermissionRecordChunkRows

/-! Print every true negative-to-positive cyclic implication, with all
wraparound names computed from the loop counters and no incidence table. -/
namespace Paper7.PermissionFixedRecordCycles
open PermissionFixedPhaseBytes PermissionFixedPhaseCycle PermissionRecordChunkRows PermissionRecordChunks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public CircuitLanguages.Preparation.CountCompiler.GateCNF
open PermissionExposedWriteLoop DefinitionalCNF
theorem row_length (w:ℕ) (C:Clause ℕ):(row w C).length=1+C.length*(w+2):=by
  have fields (l:Clause ℕ):(l.flatMap (fun q=>q.2::CircuitEncoding.Code.field w q.1)).length=l.length*(w+1):=by
    induction l with
    | nil=>simp
    | cons p l ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,CircuitEncoding.Code.field_length,ih,Nat.succ_mul];omega
  simp only [row,List.length_append,List.length_replicate,List.length_singleton,fields];ring
def phase (h v j:Term k):=(v.times (h.plus (.constant 1))).plus j
def nextT (h j:Term k):=chooseTerm j h (j.plus (.constant 1)) (.constant 0)
def one (w h v j:Term k):=clause w [(phase h v j,sign false),(phase h v (nextT h j),sign true)]
def rowBytes (w:Term k):=(Term.constant 1).plus ((Term.constant 2).times (w.plus (.constant 2)))
def inside (w h x:Term k):Chunk k:=.each (h.plus (.constant 1)) (rowBytes w) (one w.up h.up x.up index)
def body (w h n:Term k):Chunk k:=.each n ((h.plus (.constant 1)).times (rowBytes w)) (inside w.up h.up index)
theorem one_row (m:ℤ→Bool) (N:ℕ) (w h n x j:Term k) (v:Fin k→ℕ) (hx:x.eval v<n.eval v) (hj:j.eval v≤h.eval v)
    (fits:n.eval v*(h.eval v+1)≤2^w.eval v):
    Spells m N (one w h x j) v (row (w.eval v) (pair_ (h.eval v) (x.eval v) (j.eval v))):=by
  have value:(nextT h j).eval v=successor_ (h.eval v) (j.eval v):=by
    rw [nextT,term_choice];unfold successor_;by_cases eq:j.eval v=h.eval v
    · rw [if_neg (by omega),if_pos eq];rfl
    · rw [if_pos (by omega),if_neg eq];rfl
  have less (a:ℕ) (ha:a≤h.eval v):x.eval v*(h.eval v+1)+a<2^w.eval v:=by
    have upper:=(Nat.mul_le_mul_right (h.eval v+1) hx).trans fits;rw [Nat.succ_mul] at upper;omega
  have succ:successor_ (h.eval v) (j.eval v)≤h.eval v:=by unfold successor_;split <;>omega
  apply written
  refine .cons ⟨?_,less _ hj,fixed ..⟩ (.cons ⟨?_,less _ succ,fixed ..⟩ .nil)
  · simp only [phase,Term.times_value,Term.plus,Term.eval,Bin.eval]
  · change (phase h x (nextT h j)).eval v=_;simp only [phase,Term.times_value,Term.plus,Term.eval,Bin.eval,value]
theorem group_row (m:ℤ→Bool) (N:ℕ) (w h n x:Term k) (v:Fin k→ℕ) (hx:x.eval v<n.eval v) (fits:n.eval v*(h.eval v+1)≤2^w.eval v):
    Spells m N (inside w h x) v (rows_ (w.eval v) (PermissionFixedPhaseCycle.group_ (h.eval v) (x.eval v))):=by
  let block_:=fun j=>row (w.eval v) (pair_ (h.eval v) (x.eval v) j)
  change Spells _ _ _ _ (((List.range _).map _).flatMap _)
  rw [List.flatMap_map]
  apply Spells.each (f:=block_)
  · intro j hj;let V:=extend v j
    have own:=one_row m N w.up h.up n.up x.up index V (by simpa only [V,Term.lifted] using hx)
      (by rw [show index.eval V=j from index_value ..,Term.lifted];exact Nat.le_of_lt_succ hj)
      (by simpa only [V,Term.lifted] using fits)
    simpa only [V,Term.lifted,index_value] using own
  · intro j _;rw [show (block_ j).length=1+2*(w.eval v+2) from row_length _ _]
    simp only [rowBytes,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem table (m:ℤ→Bool) (N:ℕ) (w h n:Term k) (v:Fin k→ℕ) (fits:n.eval v*(h.eval v+1)≤2^w.eval v):
    Spells m N (body w h n) v (rows_ (w.eval v) (cycles_ (n.eval v) (h.eval v))):=by
  let sizes (x:ℕ):=(rows_ (w.eval v) (PermissionFixedPhaseCycle.group_ (h.eval v) x)).length
  have space (x:ℕ):sizes x=(h.eval v+1)*(rowBytes w).eval v:=by
    change (((List.range _).map _).flatMap _).length=_;rw [List.flatMap_map]
    apply PermissionExposedRecordScan.tlen;intro j _;rw [row_length]
    simp only [pair_,List.length_cons,List.length_nil,rowBytes,Term.times_value,Term.plus,Term.eval,Bin.eval]
  unfold cycles_ rows_;rw [List.flatMap_assoc]
  apply Spells.each
  · intro i hi
    have raw:=group_row m N w.up h.up n.up index (extend v i) (by rw [index_value,Term.lifted];exact hi)
      (by simpa only [Term.lifted] using fits)
    simpa only [rows_,Term.lifted,index_value] using raw
  · intro i _;exact (space i).trans (Term.times_value (h.plus (.constant 1)) (rowBytes w) v).symm
#print axioms table
end Paper7.PermissionFixedRecordCycles
