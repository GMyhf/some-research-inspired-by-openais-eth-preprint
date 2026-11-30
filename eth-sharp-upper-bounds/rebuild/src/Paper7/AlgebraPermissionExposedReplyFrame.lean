import Paper7.AlgebraPermissionExposedScheduleTest
import Paper7.AlgebraPermissionExposedSignedDigits
import Paper7.NativeBinaryMask

/-! A reply track stores each original little-endian bit beside its
presence flag. Reading its last occupied cell recovers the real sign
bit even when distinct queries have different native precisions. -/
namespace Paper7.PermissionExposedReplyFrame
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
  PermissionExposedPackingFormula PermissionExposedScheduleTest PermissionExposedPublicPowers

def headAt (a i:ℕ):=a+2*i
def headT (a i:Term d):=a.plus ((Term.constant 2).times i)
def dataT (a i:Term d):=inc (headT a i)
theorem head_value (a i:Term d) (v:Fin d→ℕ):(headT a i).eval v=headAt (a.eval v) (i.eval v):=by
  simp only [headT,headAt,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem data_value (a i:Term d) (v:Fin d→ℕ):(dataT a i).eval v=headAt (a.eval v) (i.eval v)+1:=by
  change (headT a i).eval v+1=_;rw [head_value]

def Seen (a S k:ℕ) (x:Word (k+1)) (raw:ℤ→Bool):Prop:=
  (∀i≤S,raw (headAt a i)=decide (i<k+1)) ∧ (∀i<k+1,raw (headAt a i+1:ℕ)=x.val.testBit i)
def last_ (a S:Term d):Formula d:=
  let i:Term (d+1):=.var (Fin.last d)
  .any S (and_ (.bit (headT a.up i)) (and_ (Formula.same false (.bit (headT a.up (inc i)))) (.bit (dataT a.up i))))
def read (a S j:Term d):Formula d:=
  let end_:=last_ a S
  .branch ((inc j).minus S) (.constant 0) (Formula.choose (.bit (headT a j)) (.bit (dataT a j)) end_) end_

theorem last_bit (a S:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (k:ℕ) (x:Word (k+1)) (dst:ℕ)
    (fits:k+1≤S.eval v) (room:a.eval v+2*(S.eval v+1)≤dst) (frame:Seen (a.eval v) (S.eval v) k x raw):
    (last_ a S).Yields v raw dst (x.val.testBit k):=by
  let src:=a.eval v;let max_:=S.eval v
  let P:=fun i=>i<k+1 ∧ ¬ i+1<k+1 ∧ raw (headAt src i+1:ℕ)=true
  have loc (i:ℕ) (hi:i≤max_):headAt src i+1<dst:=by change src+2*i+1<dst;change src+2*(max_+1)≤dst at room;omega
  have flags:=frame.1
  have law:=any_ S _ v raw dst P (by
    intro j hj;let w:=extend v j;let i:Term (d+1):=.var (Fin.last d)
    have iv:i.eval w=j:=by simp only [i,w,Term.eval,extend,Fin.lastCases_last]
    have here:(headT a.up i).eval w=headAt src j:=by rw [head_value,iv,Term.lifted]
    have next_:(headT a.up (inc i)).eval w=headAt src (j+1):=by rw [head_value,Term.lifted];change headAt src (i.eval w+1)=_;rw [iv]
    have data_:(dataT a.up i).eval w=headAt src j+1:=by rw [data_value,iv,Term.lifted]
    have tag:Means (.bit (headT a.up i)) w raw dst (j<k+1):=by
      apply read_ _ _ _ _ (by rw [here];exact (Nat.lt_succ_self _).trans (loc _ hj.le))
      rw [here,flags j hj.le,decide_eq_true_eq]
    have endtag:Means (.bit (headT a.up (inc i))) w raw dst (j+1<k+1):=by
      apply read_ _ _ _ _ (by rw [next_];exact (Nat.lt_succ_self _).trans (loc _ hj))
      rw [next_,flags _ hj,decide_eq_true_eq]
    have bit:Means (.bit (dataT a.up i)) w raw dst (raw (headAt src j+1:ℕ)=true):=by
      apply read_ _ _ _ _ (by rw [data_];exact loc _ hj.le);rw [data_]
    exact both _ _ tag (both _ _ (negative _ endtag) bit))
  refine ⟨law.1,Bool.eq_iff_iff.mpr (law.2.trans ?_)⟩
  constructor
  · rintro ⟨i,_,lo,hi,bit⟩;have same:i=k:=by omega
    subst i;exact (frame.2 k (by omega)).symm.trans bit
  · intro yes;exact ⟨k,by omega,by omega,by omega,(frame.2 _ (by omega)).trans yes⟩

theorem read_bit (a S j:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (k:ℕ) (x:Word (k+1)) (dst:ℕ)
    (fits:k+1≤S.eval v) (room:a.eval v+2*(S.eval v+1)≤dst) (frame:Seen (a.eval v) (S.eval v) k x raw):
    (read a S j).Yields v raw dst (if j.eval v<k+1 then x.val.testBit (j.eval v) else x.val.testBit k):=by
  let n:=j.eval v;let lim:=S.eval v;let p:=j.eval v<k+1
  have sign:=last_bit a S v raw k x dst fits room frame
  apply Formula.branch_yields
  · intro inside
    have bound:n<lim:=by change j.eval v+1-S.eval v=0 at inside;omega
    have low:headAt (a.eval v) n+1<dst:=by change a.eval v+2*n+1<dst;change a.eval v+2*(lim+1)≤dst at room;omega
    have tag:Formula.Yields (.bit (headT a j)) v raw dst (decide (n<k+1)):=by
      apply Formula.bit_yields _ _ _ (by rw [head_value];exact (Nat.lt_succ_self _).trans low)
      rw [head_value];exact frame.1 _ bound.le
    have at_:Formula.Yields (.bit (dataT a j)) v raw dst (raw (headAt (a.eval v) n+1:ℕ)):=by
      apply Formula.bit_yields _ _ _ (by rw [data_value];exact low);rw [data_value]
    have found:=Formula.choose_yields _ _ _ tag at_ sign
    by_cases short:n<k+1
    · simpa only [decide_eq_true short,ite_true,if_pos short,(frame.2 _ short),n] using found
    · simpa only [decide_eq_false short,Bool.false_eq_true,ite_false,if_neg short,n] using found
  · intro beyond
    have late:¬j.eval v<k+1:=by change j.eval v+1-S.eval v≠0 at beyond;omega
    rw [if_neg late];exact sign

#print axioms read_bit
end Paper7.PermissionExposedReplyFrame
