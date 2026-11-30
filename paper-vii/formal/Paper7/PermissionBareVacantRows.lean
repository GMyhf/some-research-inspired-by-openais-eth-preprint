import Paper7.PermissionBareSegmentTest
import Paper7.PermissionBarePrefixMachine

/-! For every full cell, independently of its owner class, materialize
the vacancy flag and its exact running rank. The same true source
bank serves either the quarter-segment or half-baseline stride. -/
namespace Paper7.PermissionBareVacantRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open PermissionExposedFirstFit CircuitLanguages.Preparation PermissionBareSegmentBits
open DNNF.Explicit.NativeLayout PermissionExposedPackingFormula
open scoped Classical

def amount (Q H:Term d):Term d:=(shifted Q).times (shifted Q) |>.times H

def flags (A K Q R H B:Term d):Family d:=
  ResidueSlices.paint (amount Q H) B (.same false (test A.up K.up Q.up R.up H.up (ResidueSlices.index d)))

def vacant {q:ℕ} [NeZero q] (R K:ℕ) (es:ℕ→Pair q) (H s:ℕ):Bool:=
  (List.finRange q).all fun r=>(List.finRange q).all fun c=>
    (List.range R).all fun z=>decide (s≠coord q H (4096*r.val) (4096*c.val) z ∨ state R es K r c≤z)

theorem vacancy {q:ℕ} [NeZero q] (R K:ℕ) (es:ℕ→Pair q) (H s:ℕ):vacant R K es H s=true ↔ ¬Old R K es H s:=by
  simp only [vacant,Old,List.all_eq_true,List.mem_finRange,forall_const,List.mem_range,decide_eq_true_eq]
  constructor
  · intro ok ⟨r,c,z,h,e,lt⟩;rcases ok r c z h with no|le
    · exact no e
    · omega
  · intro no r c z h;by_cases e:s=coord q H (4096*r.val) (4096*c.val) z
    · right;by_contra neg;exact no ⟨r,c,z,h,e,by omega⟩
    · exact .inl e

theorem produced (A K Q R H B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (qq:Q.eval v=q) (data_:returned (R.eval v) (K.eval v) (A.eval v) es m)
    (bound:A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v)≤B.eval v):
    let out:=rows 0 m ((flags A K Q R H B).rows v)
    agree (B.eval v) out m ∧ ∀s<(amount Q H).eval v,out (B.eval v+s:ℕ)=vacant (R.eval v) (K.eval v) es (H.eval v) s:=by
  let f:=fun s=>vacant (R.eval v) (K.eval v) es (H.eval v) s
  let g:=Formula.same false (test A.up K.up Q.up R.up H.up (ResidueSlices.index d))
  have checked (s:ℕ):Means g (extend v s) m (A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v))
       (¬Old (R.eval v) (K.eval v) es (H.eval v) s):=by
    obtain ⟨safe,yes⟩:=tested A.up K.up Q.up R.up H.up (ResidueSlices.index d) (extend v s) m q es
      ((Term.lifted ..).trans qq) (by simpa only [Term.lifted] using data_)
    apply negative
    simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using And.intro safe yes
  have safe (s:ℕ) (_:s<(amount Q H).eval v):g.safe (extend v s) (B.eval v):=(g.tree (extend v s)).increase bound (checked s).1
  obtain ⟨bits,keeps⟩:=ResidueSlices.painted (amount Q H) B g v m safe
  refine ⟨keeps,?_⟩;intro s hs
  exact (bits ⟨s,hs⟩).trans (Bool.eq_iff_iff.mpr ((checked s).2.trans (vacancy ..).symm))

def program (A K Q R H B:Term d):Family d:=.seq (flags A K Q R H B) (PermissionBarePrefixMachine.grid B (amount Q H))
theorem executed (A K Q R H B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (qq:Q.eval v=q) (data_:returned (R.eval v) (K.eval v) (A.eval v) es m)
    (bound:A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v)≤B.eval v):
    let n:=amount Q H;let word:=vacant (R.eval v) (K.eval v) es (H.eval v);let out:=rows 0 m ((program A K Q R H B).rows v)
    agree (B.eval v) out m ∧ (∀i<n.eval v,out (B.eval v+i:ℕ)=word i) ∧ ∀i≤n.eval v,∀j≤n.eval v,
      out (PermissionExposedShiftMachine.spot ((PermissionBarePrefixMachine.gridA B n).eval v) (n.eval v+1) i j)=
        decide (j=PermissionExposedCompactRank.rank word i):=by
  obtain ⟨keep,flags_⟩:=produced A K Q R H B v m q es qq data_ bound
  obtain ⟨left_,rank_⟩:=PermissionBarePrefixMachine.generated B (amount Q H) v _ _ flags_
  simp only [program,Family.rows,rows_append]
  have eq:(PermissionBarePrefixMachine.base B (amount Q H)).eval v=B.eval v+(amount Q H).eval v:=rfl
  exact ⟨fun i hi=>(left_ i (by omega)).trans (keep i hi),fun i hi=>(left_ _ (by omega)).trans (flags_ i hi),rank_⟩

end Paper7.PermissionBareVacantRows
#print axioms Paper7.PermissionBareVacantRows.executed
