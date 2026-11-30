import Paper7.PermissionGeneralPhaseScan

/-! Replay the real old clause tape in chronological order. Its literal
occurrence positions are the phases of the regular ternary-degree clone. -/
namespace Paper7.PermissionGeneralPhaseRows
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
open PermissionExposedWriteLoop PermissionGeneralPhaseRow PermissionFixedPhaseBytes
open PermissionExposedLinkBlocks (idx idx_eval)
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
def block_ (F:CNF (Fin n)) (w i:ℕ):List Bool:=if h:i<F.length then row w (signedRow F ⟨i,h⟩) else []
theorem prefix_length (F:CNF (Fin n)) (w i:ℕ) (max:i≤F.length):(tape (block_ F w) i).length=i+total (F.take i)*(w+2):=by
  induction i with
  | zero=>simp [tape,total]
  | succ i ih=>
    have hi:i<F.length:=max
    rw [extend_,List.length_append,ih hi.le,block_,dif_pos hi,PermissionGeneralPhaseRowExecution.row_length,List.take_succ_eq_append_getElem hi]
    simp only [total,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Fin.getElem_fin];ring
theorem all_bytes (F:CNF (Fin n)) (w:ℕ):tape (block_ F w) F.length=rows_ w (stamp (total F) 0 (number F)):=by
  rw [tape,PermissionExposedOrderedBytes.tape_eq,rows_,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [stamp_len,number,rename]
  · intro i hi hj
    have within:i<F.length:=by simpa only [List.length_ofFn] using hi
    let r:Fin F.length:=⟨i,within⟩
    let k:Fin (number F).length:=⟨i,by simpa only [number,rename,List.length_map] using within⟩
    rw [List.getElem_ofFn,List.getElem_map,block_,dif_pos within]
    change row w (signedRow F r)=row w ((stamp (total F) 0 (number F))[k.val]'_)
    rw [stamp_at];apply congrArg (row w)
    have mass:total ((number F).take i)=total (F.take i):=by simp only [number,rename,←List.map_take,total,List.map_map,Function.comp_def,List.length_map]
    change signedRow F r=label (total F) (0+total ((number F).take i)) ((number F)[i]'_)
    rw [Nat.zero_add,mass]
    change signedRow F r=label _ _ ((F.map (fun C=>C.map (fun l=>(l.1.val,l.2))))[i]'_)
    rw [List.getElem_map]
    apply List.ext_getElem
    · simp [signedRow,label,r]
    · intro j ja jb
      have jq:j<F[r].length:=by simpa only [signedRow,List.length_ofFn] using ja
      let t:Fin F[r].length:=⟨j,jq⟩
      simp only [signedRow,label,List.getElem_ofFn,Fin.getElem_fin,List.getElem_map]
      refine Prod.ext ?_ ?_
      swap
      · rfl
      change F[r][j].1.val*(total F+1)+(numbering F ⟨r,t⟩).val+1=F[r][j].1.val*(total F+1)+total (F.take i)+j+1
      rw [PermissionExposedSourceOrdinal.position]
      change F[r][j].1.val*(total F+1)+(total (F.take i)+j)+1=F[r][j].1.val*(total F+1)+total (F.take i)+j+1
      simp only [Nat.add_assoc]

def program (a:Layout d) (H w dst cap:Term d):Family d:=
  .each a.rows_ (PermissionGeneralPhaseScan.program a.up H.up (idx d) w.up dst.up cap.up)
theorem emitted (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (H w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (pre:Ready F a v m) (occ:H.eval v=total F)
    (bits:n*(total F+1)≤2^w.eval v) (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+F.length+total F*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (rows_ (w.eval v) (stamp (total F) 0 (number F))) m (rows 0 m ((program a H w dst cap).rows v)):=by
  rw [←all_bytes];let b:=block_ F (w.eval v)
  have full:dst.eval v+(tape b F.length).length≤cap.eval v:=by dsimp only [b];rw [prefix_length _ _ _ le_rfl,List.take_length];omega
  rw [←pre.rows_] at full ⊢
  apply PermissionExposedWriteLoop.printed _ _ v m (a.end_.eval v) _ _ b space full
  intro j hj mem save;let z:=extend v j;have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
  let c:Fin F.length:=⟨j,hj.trans_eq pre.rows_⟩
  have before:=prefix_length F (w.eval v) j c.isLt.le
  have next_:dst.eval v+(tape b (j+1)).length≤cap.eval v:=(Nat.add_le_add_left (PermissionExposedWriteLoop.mono b hj) _).trans full
  rw [extend_,List.length_append] at next_;change dst.eval v+((tape b j).length+(block_ F (w.eval v) j).length)≤_ at next_
  rw [block_,dif_pos c.isLt,PermissionGeneralPhaseRowExecution.row_length] at next_
  change dst.eval v+((tape b j).length+(1+F[c].length*(w.eval v+2)))≤cap.eval v at next_
  have lifted:=PermissionExposedSourceLocation.lift (retained pre save) j
  have one:=PermissionGeneralPhaseScan.row_bytes F three a.up H.up (idx d) w.up dst.up cap.up z mem lifted c
    ((lv _).trans occ) (idx_eval ..) (by rw [lv];exact bits) (by change a.end_.up.eval z≤_;rw [lv,lv];exact space)
    (by rw [lv,lv,lv];change dst.eval v+j+total (F.take j)*(w.eval v+2)+1+F[c].length*(w.eval v+2)≤_;rw [before] at next_;omega)
  change Writes _ (dst.eval v+(tape b j).length) (block_ F _ j) _ _
  rw [before,block_,dif_pos c.isLt];simpa only [lv,Nat.add_assoc] using one
#print axioms all_bytes
#print axioms emitted
end Paper7.PermissionGeneralPhaseRows

