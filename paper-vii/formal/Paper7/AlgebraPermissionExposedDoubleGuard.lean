import Paper7.AlgebraPermissionExposedDoubleBatch
import Paper7.AlgebraPermissionExposedGuardBatch

/-! The raw source decides both early exits before the complete native
request batch is constructed. Active points each carry their two fields. -/
namespace Paper7.PermissionExposedDoubleGuard
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedLinkBlocks PermissionExposedDoubleFrame PermissionExposedDoubleBatch PermissionExposedWriteLoop
  PermissionTransferTables WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueVerdict
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable def content {q:ℕ} (F:CNF (Fin q)) (P:Family 7) (s n:Term 7) (A h:ℕ):List Bool:=
  if h=0 then [] else if []∈F then [] else batch F A h P s n

def program (Q:Family 7) (s n:Term 7) (a:Layout d) (A H dst cap:Term d):Family d:=
  let b:=PermissionExposedMeasuredSigned.high cap
  .branch H (.constant 0) .empty (.seq (PermissionExposedGuardBatch.allow a b) (NativeFamilyGuard.template (PermissionExposedDoubleBatch.program Q s n a A H dst cap) b))

theorem written {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (Q:Family 7) (s n:Term 7) (a:Layout d) (A H dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (nv:q≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v)
    (src:a.end_.eval v≤dst.eval v) (room:dst.eval v+nrow (H.eval v)*cells n (A.eval v)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (content F Q s n (A.eval v) (H.eval v)) m
      (rows 0 m ((program Q s n a A H dst cap).rows v)):=by
  by_cases hz:H.eval v=0
  · rw [program,Family.rows,show ((Term.constant 0:Term d)).eval v=0 from rfl,if_pos hz,content,if_pos hz]
    exact PermissionExposedWriting.empty .. 
  let b:=PermissionExposedMeasuredSigned.high cap
  let check:=PermissionExposedGuardBatch.allow a b;let P:=PermissionExposedDoubleBatch.program Q s n a A H dst cap
  let mid:=rows 0 m (check.rows v);let last_:=rows 0 mid ((NativeFamilyGuard.template P b).rows v)
  have bv:b.eval v=cap.eval v+1:=rfl
  have base:dst.eval v≤cap.eval v:=(Nat.le_add_right _ _).trans room
  have test:=PermissionExposedEmptyScan.computed F m h.known a.ptr a.rows_ a.bytes_ (PermissionExposedMeasuredSigned.high cap) b v
    h.ptr h.rows_ h.len (h.cursors.trans (src.trans (base.trans (Nat.le_succ _)))) le_rfl
  obtain ⟨bit_,saved⟩:=PermissionExposedVerdictArray.negated _ b _ v m _ test m (fun _ _=>rfl)
  have flag:mid (b.eval v)= !(decide ([]∈F)):=bit_
  have before:agree (cap.eval v+1) mid m:=saved
  have inside:=PermissionExposedParameterScan.room P b v
  have cell (j:ℕ) (hj:j<cap.eval v+1):last_ j=if mid (b.eval v) then rows 0 mid (P.rows v) j else mid j:=
    NativeFamilyGuard.executed P b v mid j (hj.trans (bv ▸ inside))
  rw [program,Family.rows,show ((Term.constant 0:Term d)).eval v=0 from rfl,if_neg hz,Family.rows,rows_append,content,if_neg hz]
  by_cases zero:[]∈F
  · rw [if_pos zero]
    have stopped:agree (cap.eval v+1) last_ m:=by
      intro j hj;have curr:=cell j hj
      rw [flag,decide_eq_true zero] at curr;exact curr.trans (before j hj)
    exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (by simpa only [List.length_nil,Nat.add_zero] using base.trans (Nat.le_succ _)) stopped (PermissionExposedWriting.empty ..)
  · rw [if_neg zero]
    have acting:agree (cap.eval v+1) last_ (rows 0 mid (P.rows v)):=by
      intro j hj;have curr:=cell j hj
      rw [flag,decide_eq_false zero] at curr;exact curr
    have kept:=retained h (fun j hj=>before j (by omega))
    have done:=PermissionExposedDoubleBatch.printed F three Q s n a A H dst cap v mid kept occ nv nr nh src room
    have length_:(batch F (A.eval v) (H.eval v) Q s n).length=nrow (H.eval v)*cells n (A.eval v):=PermissionExposedDoubleBatch.length_ ..
    exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (by rw [length_];exact room.trans (Nat.le_succ _)) acting (PermissionExposedMeasuredSigned.prior before done)

def counted (Q:Family 7) (s n:Term 7) (a:Layout d) (A dst cap:Term d):Family d:=
  PermissionExposedOccurrenceCounter.select_ a.ptr a.rows_ a.bytes_ (program Q s n a.up A.up (idx d) dst.up cap.up)

theorem measured {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (Q:Family 7) (s n:Term 7) (a:Layout d) (A dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (nv:q≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v)
    (src:a.end_.eval v≤dst.eval v) (room:dst.eval v+nrow (total F)*cells n (A.eval v)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (content F Q s n (A.eval v) (total F)) m
      (rows 0 m ((counted Q s n a A dst cap).rows v)):=by
  let H:=Fintype.card (Position F);let t:=extend v H
  have lv (T:Term d):T.up.eval t=T.eval v:=Term.lifted ..
  have ix:(idx d).eval t=total F:=(idx_eval v H).trans (PermissionDiagonalOrder.measured F)
  rw [counted,PermissionExposedOccurrenceCounter.picked F _ _ _ _ v h.ptr h.rows_ h.len]
  have out:=written F three Q s n a.up A.up (idx d) dst.up cap.up t m (lift h H) ix
    (by rw [lv];exact nv) (by rw [lv];exact nr) (by rw [lv];exact nh)
    (by change a.end_.up.eval t≤_;rw [lv,lv];exact src) (by rw [ix,lv,lv,lv];exact room)
  simpa only [lv,ix] using out

#print axioms measured
end Paper7.PermissionExposedDoubleGuard
