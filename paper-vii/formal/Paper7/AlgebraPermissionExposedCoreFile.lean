import Paper7.AlgebraPermissionExposedSampleSizes
import Paper7.AlgebraPermissionExposedBatchSource
import Paper7.AlgebraPermissionExposedNamedIncidence

/-! The undiluted signed core has its own actual standard file. Its
four machine dimensions and its length are computed from this sample,
including an empty word, empty rows and isolated source declarations. -/
namespace Paper7.PermissionExposedCoreFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer PermissionExposedSampleSizes
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Matrix Classical

theorem zero_pad {s:ℕ} (G:CNF (Fin s)):PermissionExposedNamedFile.padded G 0=G:=by
  have same (D:Clause (Fin s)):D.map (fun p=>(Fin.castAdd 0 p.1,p.2))=D:=by
    apply List.ext_getElem (List.length_map ..);intro i hi hj;rw [List.getElem_map];rfl
  simp only [PermissionExposedNamedFile.padded,PermissionExposedNamedFile.tail_,List.ofFn_zero,List.append_nil,rename]
  apply List.ext_getElem (List.length_map ..);intro i hi hj;rw [List.getElem_map];exact same _

theorem source_fee {n:ℕ} (F:CNF (Fin n)) (x y z:ℕ):
    namesCount F (length x y z)≤(write (formula F x y z)).length:=by
  let k:=length x y z;let h:=total F;let G:=formula F x y z
  have cardEq (a b:Fintype (Used F)):@Fintype.card _ a=@Fintype.card _ b:=by rw [Subsingleton.elim a b]
  have active:Fintype.card (Used F)≤h:=(cardEq _ _).le.trans ((used_count F).trans_eq (measured F))
  have inputs:=vars F x y z;have edges:=occurrences F x y z
  change total G=(2*k+1)*h at edges
  have all_:namesCount F k≤total G:=calc
    namesCount F k=Fintype.card (Used F)+h*k:=inputs
    _≤h+h*k:=Nat.add_le_add_right active _
    _≤h+h*k+h*k:=Nat.le_add_right ..
    _=total G:=by rw [edges];ring
  exact all_.trans (PermissionExposedBatchSource.source_total G)

def args (V M H x y z w:Term d):Fin 4→Term d:=
  let k:=lengthT x y z;let s:=coreVars V H k;let c:=coreVars M H k;let p:=eT H k
  ![w,c,PermissionExposedOccurrenceCounter.bytes w c p,s]

theorem values {n:ℕ} (F:CNF (Fin n)) (M V H x y z w:Term d) (v:Fin d→ℕ)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F) (rows_:M.eval v=F.length)
    (width_:w.eval v=PermissionIndexedFile.width (namesCount F (length (x.eval v) (y.eval v) (z.eval v)))
      (formula F (x.eval v) (y.eval v) (z.eval v)).length):
    Family.Window.args (args V M H x y z w) v=PermissionExposedAutomaticLayout.dim (formula F (x.eval v) (y.eval v) (z.eval v)):=by
  let X:=x.eval v;let Y:=y.eval v;let Z:=z.eval v;let G:=formula F X Y Z
  let k:=lengthT x y z;let p:=eT H k;let c:=coreVars M H k;let s:=coreVars V H k
  have size_:k.eval v=length X Y Z:=len_eval ..
  have counts:c.eval v=G.length:=by
    change M.eval v+(H.times k).eval v=G.length
    rw [Term.times_value,rows_,occ,size_];exact (row_count ..).symm
  have raw:p.eval v=total G:=by rw [e_eval,occ,size_];exact (occurrences ..).symm
  have names:s.eval v=namesCount F (length X Y Z):=by
    change V.eval v+(H.times k).eval v=_;rw [Term.times_value,used,occ,size_];exact (vars ..).symm
  have extent:(PermissionExposedOccurrenceCounter.bytes w c p).eval v=(write G).length:=by
    rw [PermissionExposedOccurrenceCounter.value,width_,counts,raw];exact (PermissionIndexedFile.length G).symm
  funext i;fin_cases i
  · exact width_
  · exact counts
  · exact extent
  · exact names

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V H x y z w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (width_:w.eval v=PermissionIndexedFile.width (namesCount F (length (x.eval v) (y.eval v) (z.eval v)))
      (formula F (x.eval v) (y.eval v) (z.eval v)).length)
    (src:a.end_.eval v≤dst.eval v) (room:dst.eval v+(write (formula F (x.eval v) (y.eval v) (z.eval v))).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (write (formula F (x.eval v) (y.eval v) (z.eval v))) m
      (rows 0 m ((PermissionExposedSignedSerializer.program a V H x y z (.constant 0) w dst cap).rows v)):=by
  let G:=formula F (x.eval v) (y.eval v) (z.eval v)
  have zero_:target F (x.eval v) (y.eval v) (z.eval v) 0=G:=zero_pad G
  have out:=PermissionExposedSignedSerializer.printed F three a V H x y z (.constant 0) w dst cap v m h used occ
    (by change w.eval v=PermissionIndexedFile.width (namesCount F ((lengthT x y z).eval v)+0)
          (target F (x.eval v) (y.eval v) (z.eval v) 0).length
        rw [Nat.add_zero,zero_,len_eval];exact width_)
    src (by change dst.eval v+(write (target F _ _ _ 0)).length≤_;rw [zero_];exact room)
  change Writes _ _ (write (target F _ _ _ 0)) _ _ at out
  rw [zero_] at out
  exact out

#print axioms written
#print axioms source_fee
end Paper7.PermissionExposedCoreFile
