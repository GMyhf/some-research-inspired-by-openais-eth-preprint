import Paper7.CircuitFeedbackWidths

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def above (W H base I J:Term k):Formula k:=
  whenLT H J (cell (labelBase base (span W) I) (plus1 W) W J) (.fixed false)

theorem above_value (W H base I J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (u dst:ℕ) (f:ℕ→ℕ→Bool)
    (row:I.eval v<u) (col:J.eval v<W.eval v+1) (space:base.eval v+u*((W.eval v+1)*(W.eval v+1))≤dst)
    (data_:Board m (base.eval v) u ((W.eval v+1)*(W.eval v+1)) (fun i=>flatRank (W.eval v) (f i))):
    (above W H base I J).Yields v m dst (if H.eval v<J.eval v then decide (CompactRank.count (f (I.eval v)) (W.eval v)=J.eval v) else false):=by
  apply lift_lt H J _ _ _ (fixed_yields ..)
  let w:=W.eval v;let i:=I.eval v;let j:=J.eval v;let z:=(w+1)*(w+1)
  let a:=labelBase base (span W) I
  have at_:a.eval v=base.eval v+i*z:=by rw [labelBase_value,span_value]
  have room:a.eval v+z≤dst:=by
    rw [at_];have le:=Nat.mul_le_mul_right z (Nat.succ_le_of_lt row);rw [Nat.succ_mul] at le
    change i*z+z≤u*z at le
    exact (show base.eval v+i*z+z≤base.eval v+u*z by omega).trans space
  have here:Board m (a.eval v) (w+1) (w+1) (fun s t=>decide (CompactRank.count (f i) s=t)):=by
    intro s hs t ht;rw [at_];exact rank_cell m (base.eval v) u w f data_ i row ⟨s,hs⟩ ⟨t,ht⟩
  exact at_cell a (plus1 W) W J v m dst _ (w+1) (w+1) w j _ rfl rfl rfl rfl (Nat.lt_succ_self _) col room here

def exceeds (W H base I:Term k):Formula k:=Formula.any (plus1 W) (above W.up H.up base.up I.up (last k))
theorem exceeds_value (W H base I:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (u dst:ℕ) (f:ℕ→ℕ→Bool)
    (row:I.eval v<u) (space:base.eval v+u*((W.eval v+1)*(W.eval v+1))≤dst)
    (data_:Board m (base.eval v) u ((W.eval v+1)*(W.eval v+1)) (fun i=>flatRank (W.eval v) (f i))):
    (exceeds W H base I).Yields v m dst (decide (H.eval v<CompactRank.count (f (I.eval v)) (W.eval v))):=by
  let w:=W.eval v;let h:=H.eval v;let n:=CompactRank.count (f (I.eval v)) w
  let want:=fun j:ℕ=>if h<j then decide (n=j) else false
  have all_:=any_results (plus1 W) (above W.up H.up base.up I.up (last k)) v m dst want (by
    intro j hj;let e:=CounterCode.Stmt.Emitter.extend v j
    simpa only [want,h,n,w,e,Term.lifted,last_value] using above_value W.up H.up base.up I.up (last k) e m u dst f
      (by rwa [Term.lifted]) (by rw [last_value,Term.lifted];exact hj) (by simpa only [e,Term.lifted] using space)
      (by simpa only [e,Term.lifted] using data_))
  have eq:((List.range (w+1)).any want)=decide (h<n):=by
    apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,ok⟩;unfold want at ok;split at ok
      · next lt=>exact (of_decide_eq_true ok) ▸ lt
      · contradiction
    · intro lt;refine ⟨n,Nat.lt_succ_of_le (Ordinal.bound _ _),?_⟩;simp [want,lt]
  change (exceeds W H base I).Yields v m dst (decide (h<n));rw [←eq];exact all_

def verdict (U W H base:Term k):Formula k:=
  binary (fun z _=>!z) (Formula.any U (exceeds W.up H.up base.up (last k))) (.fixed false)
def correct (u w h:ℕ) (f:ℕ→ℕ→Bool):Bool:=!(List.range u).any (fun i=>decide (h<CompactRank.count (f i) w))

theorem correct_iff (u w h:ℕ) (f:ℕ→ℕ→Bool):correct u w h f=true↔∀i:Fin u,CompactRank.count (f i.val) w≤h:=by
  simp only [correct,Bool.not_eq_true',List.any_eq_false,List.mem_range,decide_eq_true_eq,not_lt]
  exact ⟨fun a i=>a i.val i.isLt,fun a i hi=>a ⟨i,hi⟩⟩

theorem verdict_value (U W H base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (f:ℕ→ℕ→Bool)
    (space:base.eval v+U.eval v*((W.eval v+1)*(W.eval v+1))≤dst)
    (data_:Board m (base.eval v) (U.eval v) ((W.eval v+1)*(W.eval v+1)) (fun i=>flatRank (W.eval v) (f i))):
    (verdict U W H base).Yields v m dst (correct (U.eval v) (W.eval v) (H.eval v) f):=by
  apply binary_results _ _ _ _ (fixed_yields ..)
  apply any_results;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
  simpa only [e,Term.lifted,last_value] using exceeds_value W.up H.up base.up (last k) e m (U.eval v) dst f
    (by rwa [last_value]) (by simpa only [e,Term.lifted] using space) (by simpa only [e,Term.lifted] using data_)

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.verdict_value

