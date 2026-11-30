import Paper7.CircuitBlocksD2ReplyIndex
import Paper7.CircuitBlocksD2ReplyBits

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def cleaned (v:ℕ) (c:ℕ→ℕ→ℕ) (q j:ℕ):ℕ:=
  if odd q=true ∧ j<1+v*(q-2) then c q j else 0

def top (a:Term k):Term k:=(a.plus a).plus ((a.plus (.constant 1)).times (a.plus (.constant 1)))
def lookup (a w q u:Term k):Term k:=((a.plus a).plus ((q.times w).times (a.plus (.constant 1)))).plus u
def digit (n j t u:Term k):Term k:=u.plus (((Term.constant 2).times ((j.times n).plus t)).plus (.constant 1))
def selectBit (n v Q q j t:Term k):Rel k:=
  let a:=countCells n v Q;let w:=recordSize n v Q
  .and (.pure_ (NativePrimeTrialFormula.oddTest q))
    (.and (.pure_ (less j ((Term.constant 1).plus (v.times (q.minus (.constant 2))))))
      (.ex (a.plus (.constant 1)) (.and (.read (lookup a.up w.up q.up index)) (.read (digit n.up j.up t.up index)))))

theorem lookup_ (a w q u:Term k) (z:Fin k→ℕ):
    (lookup a w q u).eval z=a.eval z+a.eval z+(q.eval z*w.eval z)*(a.eval z+1)+u.eval z:=by
  simp [lookup,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem digit_ (n j t u:Term k) (z:Fin k→ℕ):
    (digit n j t u).eval z=u.eval z+(2*(j.eval z*n.eval z+t.eval z)+1):=by
  simp [digit,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem top_ (a:Term k) (z:Fin k→ℕ):(top a).eval z=a.eval z+a.eval z+(a.eval z+1)*(a.eval z+1):=by
  simp [top,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem selected (n v Q q j t:Term k) (z:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ→ℕ)
    (hit:q.eval z<Q.eval z) (bit:t.eval z<n.eval z)
    (stored:agree ((countCells n v Q).eval z) m (memory (gathered (n.eval z) (v.eval z) c (Q.eval z))))
    (ranked:let W:=(recordSize n v Q).eval z;let A:=(countCells n v Q).eval z
      ∀i≤Q.eval z,∀u≤A,m (A+A+i*W*(A+1)+u:ℕ)=decide (before (n.eval z) (v.eval z) i=u)):
    (selectBit n v Q q j t).holds z m ((top (countCells n v Q)).eval z)↔
      (cleaned (v.eval z) c (q.eval z) (j.eval z)).testBit (n.eval z-1-t.eval z)=true:=by
  let N:=n.eval z;let V:=v.eval z;let C:=Q.eval z;let P:=q.eval z;let J:=j.eval z;let T:=t.eval z
  let W:=sectionSize N V C;let A:=C*W;let cap:=A+A+(A+1)*(A+1);let offset:=before N V P
  have av:(countCells n v Q).eval z=A:=by rw [countCells,Term.times_value,section_value]
  have wv:(recordSize n v Q).eval z=W:=section_value .. 
  have bound:P*W≤A:=Nat.mul_le_mul_right W hit.le
  have high:A≤cap:=by dsimp [cap];omega
  have off:offset≤A:=by
    have card:=Ordinal.bound (Ordinal.flat W (slotsAt N V)) (P*W)
    rw [prefix_length N V C P hit.le] at card;exact card.trans bound
  have scanned:∀u≤A,m (A+A+P*W*(A+1)+u:ℕ)=decide (offset=u):=by
    intro u hu;simpa only [wv,av] using ranked P hit.le u (av ▸ hu)
  have src:(gathered N V c C).length≤A:=uniform_room N V C c
  have read_ (u:ℕ) (hu:u<A+1):A+A+P*W*(A+1)+u<cap:=
    QuadraticVerifier.RankReduction.Physical.GateQueries.within (A+A) (A+1) (A+1) (P*W) u (Nat.lt_succ_of_le bound) hu
  simp only [selectBit,Rel.holds,NativePrimeTrialFormula.odd_,less_,lookup_,digit_,Term.lifted,index_value,top_,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,section_value]
  rw [av]
  change ((P.Prime ∧ P≠2) ∧ J<1+V*(P-2) ∧ ∃u<A+1,
      (A+A+P*W*(A+1)+u<cap ∧ m (A+A+P*W*(A+1)+u:ℕ)=true) ∧
      u+(2*(J*N+T)+1)<cap ∧ m (u+(2*(J*N+T)+1):ℕ)=true)↔_
  by_cases valid:odd P=true ∧ J<1+V*(P-2)
  · change _↔(cleaned V c P J).testBit (N-1-T)=true
    rw [cleaned,if_pos valid]
    have sg:=source_bit N V c C P J T hit valid.1 valid.2 bit
    have addr:offset+(2*(J*N+T)+1)<A:=sg.1.trans_le src
    have logged:m (offset+(2*(J*N+T)+1):ℕ)=(c P J).testBit (N-1-T):=(stored _ (av ▸ addr)).trans sg.2
    constructor
    · rintro ⟨_,_,u,hu,⟨_,r⟩,_,d⟩;rw [scanned u (by omega),decide_eq_true_eq] at r
      exact logged.symm.trans (r ▸ d)
    · intro given
      exact ⟨of_decide_eq_true valid.1,valid.2,offset,by omega,⟨read_ _ (by omega),by rw [scanned _ off];simp⟩,
        addr.trans_le high,logged.trans given⟩
  · change _↔(cleaned V c P J).testBit (N-1-T)=true
    rw [cleaned,if_neg valid,Nat.zero_testBit];constructor
    · rintro ⟨hp,hj,_⟩;exact (valid ⟨decide_eq_true hp,hj⟩).elim
    · intro bad;contradiction

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.selected

