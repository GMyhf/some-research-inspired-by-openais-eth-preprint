import Paper7.CircuitFeedbackThreshold

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def after (A R C:Term k):=A.plus (R.times C)
theorem after_eval (A R C:Term k) (v:Fin k→ℕ):(after A R C).eval v=A.eval v+R.eval v*C.eval v:=by
  change A.eval v+(R.times C).eval v=_;rw [Term.times_value]
def resultCell (R W H:Term k):=after (after H R W) R (span W)
def checkWidths (R W H C X A:Term k):Family k:=
  let b:=after A R W;let d:=resultCell R W A
  .seq (flagTable R W C X A) (.seq (banks R W A b) ((verdict R W H b).source d))

theorem checked (R W H C X A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool) (cut:ℕ→Bool)
    (size:W.eval v≤R.eval v) (roomC:C.eval v+R.eval v*R.eval v≤A.eval v) (roomX:X.eval v+R.eval v≤A.eval v)
    (known:Board m (C.eval v) (R.eval v) (R.eval v) f) (bits:Line m (X.eval v) (R.eval v) cut):
    let out:=rows 0 m ((checkWidths R W H C X A).rows v);let d:=(resultCell R W A).eval v
    out d=correct (R.eval v) (W.eval v) (H.eval v) (fun i j=>f i j && !cut j) ∧ agree (A.eval v) out m:=by
  let b:=after A R W;let d:=resultCell R W A
  let z:=fun i j=>f i j && !cut j
  let first_:=rows 0 m ((flagTable R W C X A).rows v)
  let second:=rows 0 first_ ((banks R W A b).rows v)
  have rb:b.eval v=A.eval v+R.eval v*W.eval v:=after_eval ..
  have dd:d.eval v=b.eval v+R.eval v*((W.eval v+1)*(W.eval v+1)):=by change (after b R (span W)).eval v=_;rw [after_eval,span_value]
  obtain ⟨line_,same⟩:=flagged R W C X A v m f cut size roomC roomX known bits
  obtain ⟨data_,keep⟩:=banked R W A b v first_ z rb.ge line_
  have out:=verdict_value R W H b v second (d.eval v) z dd.ge data_
  obtain ⟨bit,past⟩:=ResidueVerdict.formula (d.eval v) (verdict R W H b) d v second out.1 le_rfl second (fun _ _=>rfl)
  rw [out.2] at bit
  simp only [checkWidths,Family.rows,rows_append]
  exact ⟨bit,fun i hi=>(past i (hi.trans_le (by rw [dd,rb];omega))).trans ((keep i (hi.trans_le (by rw [rb];omega))).trans (same i hi))⟩

def checkCut (W G U D X H A:Term k):Family k:=
  let c:=slab A U U;let flags:=after c U U
  .seq (closure W G U D X A) (checkWidths U W H c X flags)
def answerCell (U W A:Term k):=resultCell U W (after (slab A U U) U U)

theorem checked_cut (W G U D X H A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (S:Finset (Signal w g))
    (wi:W.eval v=w) (gs:G.eval v=g) (total_:U.eval v=w+g)
    (rs:D.eval v+g*(w+g)≤A.eval v) (cs:X.eval v+(w+g)≤A.eval v)
    (data_:Board m (D.eval v) g (w+g) (valueAt p)) (flags:∀i<w+g,m (X.eval v+i:ℕ)=encodedCut (mask S) i):
    let out:=rows 0 m ((checkCut W G U D X H A).rows v)
    out ((answerCell U W A).eval v)=accepts p (H.eval v) S ∧ agree (A.eval v) out m:=by
  let n:=w+g;let c:=slab A U U;let t:=after c U U;let X_:=mask S
  let first_:=rows 0 m ((closure W G U D X A).rows v)
  obtain ⟨reach,kept⟩:=computed W G U D X A v m p X_ wi gs total_ rs cs data_ flags
  have loc:c.eval v=A.eval v+n*(n*n):=by change (slab A U U).eval v=_;rw [slab_value,total_]
  have place:t.eval v=c.eval v+n*n:=by change (after c U U).eval v=_;rw [after_eval,total_]
  have mat:Board first_ (c.eval v) n n (nameConnection p X_):=by
    intro i hi j hj;let s:=unrank (w:=w) (g:=g) ⟨i,hi⟩;let z:=unrank (w:=w) (g:=g) ⟨j,hj⟩
    have ia:addr s=i:=addr_unrank ..;have ja:addr z=j:=addr_unrank ..
    have bit:=reach s z;have rel:=numbered_cell p X_ s z
    rw [ia,ja] at bit rel;exact bit.trans rel.symm
  have cut:Line first_ (X.eval v) n (encodedCut X_):=fun i hi=>(kept _ (by change X.eval v+n≤A.eval v at cs;omega)).trans (flags i hi)
  obtain ⟨good,last_⟩:=checked U W H c X t v first_ (nameConnection p X_) (encodedCut X_)
    (by rw [wi,total_];omega) (by rw [total_,place]) (by rw [total_,place,loc];change X.eval v+n≤A.eval v at cs;omega)
    (by rwa [total_]) (by rwa [total_])
  have eq:correct n w (H.eval v) (freeBits p X_)=accepts p (H.eval v) S:=by
    apply Bool.eq_iff_iff.mpr;exact (correct_iff ..).trans (numeric_test p S (H.eval v))
  simp only [checkCut,Family.rows,rows_append]
  rw [total_,wi] at good
  exact ⟨good.trans eq,fun i hi=>(last_ i (by rw [place,loc];omega)).trans (kept i hi)⟩

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.checked_cut

