import Paper7.PermissionFixedSingleFile

/-! The zero-subdivision sample has exactly the original assignments when
every input declaration occurs. This includes empty clauses and the empty
formula. The discarded fibre for absent variables is handled explicitly. -/
noncomputable section
namespace Paper7.PermissionFixedEmptyPath
open DefinitionalCNF CNFCloning PermissionExposedUsed PermissionClauseSubdivision PermissionExposedOrderedRows
open PermissionExposedOrderedPath PermissionExposedTrimmedRecords PermissionExposedPathFields PermissionExposedNamedIncidence
open scoped Classical
variable {V:Type} (F:CNF V)
def collapse:Var F 0≃V where
  toFun:=Sum.elim id (fun q=>Fin.elim0 q.2)
  invFun:=Sum.inl
  left_inv z:=by cases z with | inl a=>rfl | inr q=>exact Fin.elim0 q.2
  right_inv _:=rfl
theorem old_row (p:Fin 0→Fin 3) (c:Fin F.length):clauseList F p (.inl c)=F[c].map (fun r=>(Sum.inl r.1,r.2)):=by
  change List.ofFn (fun j:Fin F[c].length=>(Sum.inl (owner F ⟨c,j⟩),F[c][j].2))=_
  exact List.ofFn_getElem_eq_map F[c] (fun r=>(Sum.inl r.1,r.2))
theorem predicate_ (p:Fin 0→Fin 3) (x:Var F 0→Bool):Holds (PermissionExposedOrderedPath.actual F p) x ↔ Holds F (x∘Sum.inl):=by
  let e:=rowIds F 0
  have rows_:Holds (PermissionExposedOrderedPath.actual F p) x ↔ ∀i:Index F 0,clauseValue x (clauseList F p i)=true:=by
    constructor
    · intro h i;apply h;exact List.mem_ofFn.mpr ⟨e i,by change clauseList F p (e.symm (e i))=_;rw [Equiv.symm_apply_apply]⟩
    · intro h C hc;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc;exact h _
  have cv (c:Fin F.length):clauseValue x (clauseList F p (.inl c))=clauseValue (x∘Sum.inl) F[c]:=by
    rw [old_row];simp only [clauseValue,List.any_map];rfl
  rw [rows_];constructor
  · intro h C hc;obtain ⟨j,hj,equal⟩:=List.getElem_of_mem hc;let c:Fin F.length:=⟨j,hj⟩
    rw [←equal];exact (cv c).symm.trans (h (.inl c))
  · intro h i;rcases i with c|q
    · rw [cv];exact h _ (List.getElem_mem _)
    · exact Fin.elim0 q.2
def models (p:Fin 0→Fin 3):
    {x//Holds (PermissionExposedOrderedPath.actual F p) x}≃{x//Holds F x}:=
  Equiv.subtypeEquiv ((collapse F).arrowCongr (Equiv.refl Bool)) (predicate_ F p)
def renamed {W:Type} (e:V≃W):{x//Holds (rename e F) x}≃{x//Holds F x}:=
  Equiv.subtypeEquiv (e.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)
theorem trimmed_count [Fintype V] (used:Function.Surjective (owner F)):
    Nat.card {x//Holds (trimmed F) x}=Nat.card {x//Holds F x}:=by
  haveI:IsEmpty (Unused F):=⟨fun v=>v.property (used v.val)⟩
  have e:=PermissionExposedUsed.count F
  simpa only [Fintype.card_of_isEmpty,pow_zero,Nat.mul_one,←Nat.card_eq_fintype_card] using e.symm
theorem sample_count (G:CNF (Fin n)) (used:Function.Surjective (owner G)):
    Nat.card {x//Holds (core G (PermissionFixedSingleFile.zero_ _)) x}=Nat.card {x//Holds G x}:=by
  let T:=trimmed G;let p:=ray 0 0 0
  have r:=renamed (PermissionExposedOrderedPath.actual T p) (varIds T (PermissionExposedCompactRank.ids G) 0)
  exact (Nat.card_congr r).trans ((Nat.card_congr (models T p)).trans (trimmed_count G used))
#print axioms sample_count
end Paper7.PermissionFixedEmptyPath
end
