import Paper7.AlgebraPermissionExposedRowScanner

/-! The whole old-clause prefix is written from the solely physical
source, in order. Variable record lengths also determine the exact
location of the first added binary edge. -/
namespace Paper7.PermissionExposedOriginalRows
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedOriginalRow
  PermissionExposedLinkBlocks PermissionExposedWriteLoop
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical
noncomputable def row_ {n:ℕ} (F:CNF (Fin n)) (k w i:ℕ):List Bool:=if h:i<F.length then singleRow F ⟨i,h⟩ k w else []
theorem prefix_length {n:ℕ} (F:CNF (Fin n)) (k w i:ℕ) (max:i≤F.length):
    (tape (row_ F k w) i).length=i+total (F.take i)*(w+2):=by
  induction i with
  | zero=>simp [tape,total]
  | succ i ih=>
    have hi:i<F.length:=max
    rw [extend_,List.length_append,ih hi.le,row_,dif_pos hi,PermissionExposedOriginalRow.row_length,List.take_succ_eq_append_getElem hi]
    simp only [total,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Fin.getElem_fin]
    ring

def program (a:Layout d) (V H k w dst cap:Term d):Family d:=
  .each a.rows_ (PermissionExposedRowScanner.program a.up V.up H.up k.up (idx d) w.up dst.up cap.up)
theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (V H k w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (bits:V.eval v+k.eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+F.length+total F*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (tape (row_ F (k.eval v) (w.eval v)) F.length) m
      (rows 0 m ((program a V H k w dst cap).rows v)):=by
  let b:=row_ F (k.eval v) (w.eval v)
  have full:dst.eval v+(tape b F.length).length≤cap.eval v:=by rw [prefix_length _ _ _ _ le_rfl,List.take_length];omega
  rw [←h.rows_] at full ⊢
  apply PermissionExposedWriteLoop.printed _ _ v m (a.end_.eval v) _ _ b space full
  intro j hj mem save
  let z:=extend v j
  have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
  let c:Fin F.length:=⟨j,hj.trans_eq h.rows_⟩
  have before:=prefix_length F (k.eval v) (w.eval v) j c.isLt.le
  have next_:dst.eval v+(tape b (j+1)).length≤cap.eval v:=
    (Nat.add_le_add_left (PermissionExposedWriteLoop.mono b hj) _).trans full
  rw [extend_,List.length_append] at next_
  change dst.eval v+((tape b j).length+(row_ F (k.eval v) (w.eval v) j).length)≤_ at next_
  rw [row_,dif_pos c.isLt,PermissionExposedOriginalRow.row_length] at next_
  change dst.eval v+((tape b j).length+(1+F[c].length*(w.eval v+2)))≤cap.eval v at next_
  have pre:=PermissionExposedSourceLocation.lift (retained h save) j
  have one:=PermissionExposedRowScanner.row_bytes F three a.up V.up H.up k.up (idx d) w.up dst.up cap.up z mem pre c
    ((lv _).trans used) ((lv _).trans occ) (idx_eval ..) (by rw [lv,lv,lv];exact bits)
    (by change a.end_.up.eval z≤_;rw [lv,lv];exact space)
    (by rw [lv,lv,lv];change dst.eval v+j+total (F.take j)*(w.eval v+2)+1+F[c].length*(w.eval v+2)≤_;rw [before] at next_;omega)
  change Writes _ (dst.eval v+(tape b j).length) (row_ F _ _ j) _ _
  rw [before,row_,dif_pos c.isLt]
  simpa only [lv,Nat.add_assoc] using one

#print axioms printed
end Paper7.PermissionExposedOriginalRows
