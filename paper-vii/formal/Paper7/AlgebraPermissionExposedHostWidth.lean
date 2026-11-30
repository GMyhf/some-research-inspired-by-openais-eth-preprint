import Paper7.AlgebraPermissionExposedHostSlice

/-! Measure the compact width of the true unpadded sample core on
the same tape, then run the complete placement and copy the selected
physical window. No target width enters the request interface. -/
namespace Paper7.PermissionExposedHostWidth
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer PermissionExposedSampleSizes PermissionExposedLinkBlocks
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def program (P:Family 7) (s l:Term 4) (a:Layout d) (V H x y z dst cap:Term d):Family d:=
  let count:=PermissionExposedMeasuredSigned.mass V a.rows_ H (lengthT x y z) (.constant 0)
  PermissionExposedWidthRun.program (PermissionExposedHostSlice.program P s l a.up V.up H.up x.up y.up z.up (idx d) dst.up cap.up)
    (PermissionExposedMeasuredSigned.high cap) count cap

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (P:Family 7) (s l:Term 4) (a:Layout d)
    (V H x y z dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F) (src:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+(PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P s l).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P s l) m
      (rows 0 m ((program P s l a V H x y z dst cap).rows v)):=by
  let k:=lengthT x y z;let b:=PermissionExposedMeasuredSigned.high cap
  let N:=PermissionExposedMeasuredSigned.mass V a.rows_ H k (.constant 0)
  let B:=Nat.clog 2 (N.eval v);let t:=extend v B
  let body:=PermissionExposedHostSlice.program P s l a.up V.up H.up x.up y.up z.up (idx d) dst.up cap.up
  let mid:=rows 0 m ((PermissionExposedWidthRun.prepare b N).rows v)
  let G:=formula F (x.eval v) (y.eval v) (z.eval v)
  let S:=namesCount F (length (x.eval v) (y.eval v) (z.eval v))
  have size_:N.eval v=S+G.length+1:=by
    rw [PermissionExposedMeasuredSigned.mass_value,used,occ,h.rows_,len_eval]
    change _+0+(_+0)+1=S+G.length+1
    dsimp only [S,G];rw [vars,row_count];simp only [Nat.add_zero]
  have positive:0<N.eval v:=size_ ▸ Nat.zero_lt_succ _
  obtain ⟨old,next_⟩:=PermissionExposedWidthRun.run body b N cap v m positive
  have save:agree (cap.eval v+1) mid m:=old
  have ready:=lift (retained h (fun j hj=>save j (by omega))) B
  have lv (T:Term d):T.up.eval t=T.eval v:=Term.lifted ..
  have ww:(idx d).eval t=width S G.length:=(idx_eval ..).trans (congrArg (Nat.clog 2) size_)
  have data:=PermissionExposedHostSlice.written F three P s l a.up V.up H.up x.up y.up z.up (idx d) dst.up cap.up t mid ready
    ((lv _).trans used) ((lv _).trans occ) (by rw [lv,lv,lv];exact ww)
    (by change a.end_.up.eval t≤_;rw [lv,lv];exact src) (by rw [lv,lv,lv,lv,lv];exact room)
  have wrote:Writes (cap.eval v) (dst.eval v) (PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P s l) mid
      (rows 0 mid (body.rows t)):=by simpa only [lv] using data
  exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (room.trans (Nat.le_succ _)) next_ (PermissionExposedMeasuredSigned.prior save wrote)

#print axioms written
end Paper7.PermissionExposedHostWidth
