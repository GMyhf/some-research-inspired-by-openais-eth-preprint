import Paper7.NormalBarrierModulusPhysicalCoverage
import Paper7.NormalBarrierLowWeightRound

/-! One physical monic divisor trial stores its remainder in a finite
scratch interval and writes the accumulated result at the next public
address while keeping the entire original state below it unchanged. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

def stepSpace (n h:Term k):=((h.times n).plus h).plus (.constant 2)
def stepCost (n h:ℕ):=h*n+h+2
def scratch (acc:Term k):=acc.plus (.constant 1)
def remAt (n j acc:Term k):=(scratch acc).plus ((j.plus (.constant 1)).times n)
def nextFlag (n h acc:Term k):=acc.plus (stepSpace n h)
def relation (n j acc:Term k):Rel (k+1):=.or (.read acc.up) (noBits (j.plus (.constant 1)).up (remAt n j acc).up)
def round (n h p s j acc:Term k):Family k:=
  .seq (division (j.plus (.constant 1)) s p n (scratch acc))
    (NativeGraphCounter.fill (.constant 1) (nextFlag n h acc) (nextFlag n h acc) (relation n j acc))

theorem cost_ (n h:Term k) (v:Fin k→ℕ):(stepSpace n h).eval v=stepCost (n.eval v) (h.eval v):=by
  change (h.times n).eval v+h.eval v+2=_;rw [Term.times_value];rfl

theorem tested (n h p s j acc:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (poly:Row N) (seed:ℕ) (J:ℕ)
    (size:n.eval v=N) (index_:j.eval v=J) (small:J<h.eval v)
    (space:p.eval v+N≤acc.eval v ∧ s.eval v+h.eval v≤acc.eval v)
    (candidate:Encodes m (p.eval v) poly) (low:∀i<h.eval v,m (s.eval v+i:ℕ)=seed.testBit i):
    let out:=rows 0 m ((round n h p s j acc).rows v)
    agree (acc.eval v) out m ∧ out ((nextFlag n h acc).eval v)=(m (acc.eval v) || flagAt poly seed J):=by
  let degree:=j.plus (.constant 1);let base:=scratch acc;let dst:=nextFlag n h acc
  let div:=division degree s p n base;let z:=rows 0 m (div.rows v)
  let divisor_:=digits (J+1) seed
  have dval:degree.eval v=J+1:=by change j.eval v+1=_;rw [index_]
  have loc:base.eval v=acc.eval v+1:=rfl
  have next_:dst.eval v=acc.eval v+stepCost N (h.eval v):=by change acc.eval v+(stepSpace n h).eval v=_;rw [cost_,size]
  have rloc:(remAt n j acc).eval v=base.eval v+(J+1)*N:=by
    change base.eval v+(degree.times n).eval v=_;rw [Term.times_value,size,dval]
  have inp:Encodes m (s.eval v) divisor_:=fun i=>(low i.val (by have h':=i.isLt;omega)).trans (digits_bit _ _ i).symm
  have computed:=remainder_word degree s p n base v m divisor_ poly dval size (by omega) (by omega) inp candidate
  have safe:(remAt n j acc).eval v+(J+1)≤dst.eval v:=by
    have hmul: (J+1)*N≤h.eval v*N:=Nat.mul_le_mul_right N small
    rw [rloc,loc,next_];dsimp only [stepCost];omega
  let v':=extend v 0
  have R':(remAt n j acc).up.eval v'=(remAt n j acc).eval v:=Term.lifted ..
  have semantics:=noBits_exact degree.up (remAt n j acc).up v' z (remainder divisor_ poly).1 (dst.eval v)
    ((Term.lifted ..).trans dval) (R'.symm ▸ safe) (R'.symm ▸ rloc.symm ▸ computed.2)
  have bit_:z (acc.eval v)=m (acc.eval v):=computed.1 _ (loc.symm ▸ Nat.lt_succ_self _)
  have before:acc.eval v<dst.eval v:=by rw [next_];dsimp only [stepCost];omega
  have fill:=NativeGraphCounter.filled (.constant 1) dst dst (relation n j acc) v z le_rfl
  simp only [round,Family.rows,rows_append]
  refine ⟨fun i hi=>(fill.1 _ (hi.trans before)).trans (computed.1 _ (by omega)),?_⟩
  have first:=fill.2 0 (show 0<1 by decide);rw [Nat.add_zero] at first
  apply first.trans
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.or_eq_true]
  change ((acc.up.eval v'<dst.eval v ∧ z (acc.up.eval v')=true) ∨ (noBits degree.up (remAt n j acc).up).holds v' z (dst.eval v))↔_
  rw [show acc.up.eval v'=acc.eval v from Term.lifted ..,and_iff_right before,bit_,semantics];rfl

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.tested

