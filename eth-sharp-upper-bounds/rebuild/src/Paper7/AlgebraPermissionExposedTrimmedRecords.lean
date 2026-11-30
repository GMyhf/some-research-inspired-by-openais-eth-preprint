import Paper7.AlgebraPermissionExposedOrderedBytes
import Paper7.AlgebraPermissionExposedOriginalRow
import Paper7.AlgebraPermissionExposedLinkBlocks

/-! The concrete old rows and new two-terminal rows denote the actual
ordered path on the occurring-variable subtype. The original incidence
order agrees with the compact subtype's own enumeration. -/
namespace Paper7.PermissionExposedTrimmedRecords
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedCompactRank PermissionExposedCompactOwner PermissionExposedOrderedPath PermissionExposedPathFields
  PermissionExposedSubdivisionBytes PermissionExposedOriginalRow PermissionExposedLinkBlocks
  PermissionExposedWriteLoop PermissionExposedOrderedBytes PermissionExposedPathLetters
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))

theorem ports:total (trimmed F)=total F:=by rw [←measured,←measured];exact (Fintype.card_congr (places F)).symm

theorem old (c:Fin F.length) (k w:ℕ):
    oldBytes (k:=k) (trimmed F) (PermissionExposedCompactRank.ids F) w (clauseId F c)=singleRow F c k w:=by
  let G:=trimmed F;let r:=clauseId F c
  have size_:G[r].length=F[c].length:=(congrArg List.length (at_row F c)).trans (PermissionExposedUsed.row_length F c)
  unfold oldBytes singleRow
  rw [tape,tape_eq]
  apply congrArg₂ (·++·)
  · rw [size_]
  · apply congrArg List.flatten;apply List.ext_getElem
    · simp only [List.length_ofFn];exact size_
    · intro j h₁ h₂
      simp only [List.length_ofFn] at h₁ h₂
      let J:Fin F[c].length:=⟨j,h₂⟩
      let e:Position F:=⟨c,J⟩
      let E:=places F e
      have sign_:G[r][j].2=F[c][j].2:=congrArg Prod.snd (PermissionExposedUsed.literal F e)
      have old_:=old_target F e k
      have at_:which F (numbering F e)=rank (live F) (owner F e).val:=by rw [which,Equiv.symm_apply_apply]
      simp only [List.getElem_ofFn,one,dif_pos h₂]
      change literal_ w (last_ _ _ (numbering G E).val k) G[r][j].2=literal_ w (last_ _ (which F (numbering F e)) _ k) F[c][j].2
      rw [sign_,at_]
      exact congrArg (fun q=>literal_ w q F[c][j].2) old_

def ray (x y z:ℕ):Fin (length x y z)→Fin 3:=fun j=>kind x y j.val
noncomputable def formula (x y z:ℕ):=code (trimmed F) (PermissionExposedCompactRank.ids F) (ray x y z)

theorem link (e:Position F) (x y z w:ℕ) (j:Fin (length x y z)):
    newBytes (trimmed F) (PermissionExposedCompactRank.ids F) (ray x y z) w (places F e) j=
      block (Fintype.card (Used F)) (compact F (numbering F e).val) (numbering F e).val x y z w j.val:=by
  have eq:=congrArg Prod.fst (PermissionExposedUsed.literal F e)
  change owner (trimmed F) (places F e)=tag F e at eq
  have wt:which F (numbering F e)=rank (live F) (owner F e).val:=by rw [which,Equiv.symm_apply_apply]
  simp only [newBytes,block,ray,original_rank,compact,dif_pos (numbering F e).isLt,eq,PermissionExposedCompactRank.address,wt]

#print axioms old
#print axioms link
end Paper7.PermissionExposedTrimmedRecords
