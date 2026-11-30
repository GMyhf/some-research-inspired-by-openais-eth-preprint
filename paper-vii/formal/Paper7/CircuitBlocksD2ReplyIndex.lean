import Paper7.CircuitBlocksD2ReplyOffsets

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary Source CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBarePhysicalField PermissionBarePublicFormula

def recordSize (n v q:Term k):Term k:=
  ((Term.constant 2).times (n.times ((Term.constant 1).plus (v.times (q.minus (.constant 2)))))).plus (.constant 1)
def countCells (n v Q:Term k):Term k:=Q.times (recordSize n v Q)
def rankBase (n v Q:Term k):Term k:=(countCells n v Q).plus (countCells n v Q)
def flags (n v:Term k):Test (k+2):=.both (NativePrimeTrialFormula.oddTest (line k))
  (less (col k) (recordSize n.up.up v.up.up (line k)))
def mask (n v Q:Term k):Family k:=storeGrid Q (recordSize n v Q) (countCells n v Q) (formula (flags n v))
def book (n v Q:Term k):Family k:=
  let A:=countCells n v Q;let dst:=rankBase n v Q
  .seq (mask n v Q) (rankBook A dst A)

theorem section_value (n v q:Term k) (z:Fin k→ℕ):(recordSize n v q).eval z=sectionSize (n.eval z) (v.eval z) (q.eval z):=by
  simp [recordSize,sectionSize,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]

theorem flag_table (n v Q:Term k) (z:Fin k→ℕ) (m:ℤ→Bool):
    let W:=sectionSize (n.eval z) (v.eval z) (Q.eval z);let A:=Q.eval z*W
    let out:=rows 0 m ((mask n v Q).rows z)
    Board out A (Q.eval z) W (slotsAt (n.eval z) (v.eval z)) ∧ agree A out m:=by
  let N:=n.eval z;let V:=v.eval z;let C:=Q.eval z;let W:=sectionSize N V C;let A:=C*W
  have wid:(recordSize n v Q).eval z=W:=section_value .. 
  have src:(countCells n v Q).eval z=A:=by rw [countCells,Term.times_value,wid]
  have values:=stored_grid Q (recordSize n v Q) (countCells n v Q) (formula (flags n v)) z m (slotsAt N V) (by
    intro i _ j _
    have spec:=meaning (flags n v) (inside z i j) m ((countCells n v Q).eval z)
    refine ⟨spec.1,Bool.eq_iff_iff.mpr (spec.2.trans ?_)⟩
    change ((NativePrimeTrialFormula.oddTest (line k)).holds (inside z i j) ∧
      (less (col k) (recordSize n.up.up v.up.up (line k))).holds (inside z i j))↔_
    rw [NativePrimeTrialFormula.odd_,less_,section_value,li,co,twice,twice]
    simp only [slotsAt,odd,Bool.and_eq_true,decide_eq_true_eq];rfl)
  rw [wid,src] at values;exact values

theorem indexed (n v Q:Term k) (z:Fin k→ℕ) (m:ℤ→Bool):
    let N:=n.eval z;let V:=v.eval z;let C:=Q.eval z;let W:=sectionSize N V C;let A:=C*W
    let out:=rows 0 m ((book n v Q).rows z)
    agree A out m ∧ ∀q≤C,∀u≤A,out (A+A+(q*W)*(A+1)+u:ℕ)=decide (before N V q=u):=by
  let N:=n.eval z;let V:=v.eval z;let C:=Q.eval z;let W:=sectionSize N V C;let A:=C*W
  let AT:=countCells n v Q;let dst:=rankBase n v Q
  have av:AT.eval z=A:=by dsimp only [AT];rw [countCells,Term.times_value,section_value]
  have dv:dst.eval z=A+A:=congrArg₂ Nat.add av av
  let mid:=rows 0 m ((mask n v Q).rows z);let out:=rows 0 mid ((rankBook AT dst AT).rows z)
  obtain ⟨known,keep⟩:=flag_table n v Q z m
  have data:Board mid A C W (slotsAt N V):=known
  obtain ⟨ranked,saved⟩:=rank_written AT dst AT z mid (Ordinal.flat W (slotsAt N V))
    (by rw [av];exact data.flat_read) (by rw [av,dv])
  rw [av,dv] at ranked
  rw [dv] at saved
  simp only [book,Family.rows,rows_append]
  refine ⟨fun j hj=>(saved j (by change j<A at hj;omega)).trans (keep j hj),?_⟩
  intro q hq u hu
  have i:q*W<A+1:=Nat.lt_succ_of_le (Nat.mul_le_mul_right W hq)
  have val:=ranked (q*W) i u (Nat.lt_succ_of_le hu)
  change out (A+A+q*W*(A+1)+u:ℕ)=decide (CompactRank.count (Ordinal.flat W (slotsAt N V)) (q*W)=u) at val
  have pos:CompactRank.count (Ordinal.flat W (slotsAt N V)) (q*W)=before N V q:=prefix_length N V C q hq
  rw [pos] at val
  exact val

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.indexed

