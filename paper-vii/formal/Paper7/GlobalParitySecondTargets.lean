import Paper7.GlobalParityFirstTargets

/-! Each chosen row is an actual economical occurrence-cycle block of
the source. Its copy ordinal is its chronological old literal position.
A singleton fibre has precisely the source's empty implication block. -/
noncomputable section
namespace Paper7.GlobalParitySecondTargets
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks GlobalParityChronologicalNames
open GlobalParityIndexClones PermissionBareVacancyRank OccurrenceCycle GlobalParityOrderedOccurrence
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
def signs:FixedClause.Signs F:=fun p=>F[p.1][p.2].2
def dest (u:V) (j:ℕ):ℕ:=select_ (flag F u) (total F) (if j<count F u then j else 0)
def occ (i:Fin (total F)):CNF ℕ:=
  let u:=owner F ((numbering F).symm i)
  if 1<count F u then [[(i.val,false),(dest F u (PermissionExposedCompactRank.rank (flag F u) i.val+1),true)]] else []
theorem body_ (ids:V→ℕ):
    rename (fun x=>(secondIds F x).val) (GlobalParityOrderedOccurrence.body F (secondOrder F) (signs F))=
      GlobalParityClauseStamp.content 0 (rename ids F):=by
  rw [GlobalParityClauseStamp.indexed]
  simp only [GlobalParityOrderedOccurrence.body,rename,List.map_ofFn,Function.comp_def,second_id,Nat.zero_add,signs]
theorem next_ (p:Position F):
    let u:=owner F p;let t:=GlobalParityOrderedOccurrence.name_ F (secondOrder F) p
    (secondIds F (rotate F t)).val=dest F u (PermissionExposedCompactRank.rank (flag F u) (numbering F p).val+1):=by
  let u:=owner F p;let j:=order F u ⟨p,rfl⟩
  have a:=second_next F u j
  change (secondIds F (rotate F ⟨u,j⟩)).val=dest F u (j.val+1)
  rw [a,dest]
  by_cases h:j.val+1<count F u
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · rw [if_neg h];have eq:j.val+1=count F u:=by have:=j.isLt;omega
    rw [eq,Nat.mod_self]
theorem source_:
    rename (fun x=>(secondIds F x).val) (GlobalParityOrderedOccurrence.links F (secondOrder F))=
      (List.ofFn (occ F)).flatten:=by
  let num:=fun x:Copy F=>(secondIds F x).val
  let o:=secondOrder F
  have row_ (i:Fin (total F)):rename num (block F ((secondIds F).symm i))=occ F i:=by
    let p:=(numbering F).symm i;let t:=GlobalParityOrderedOccurrence.name_ F o p;let u:=owner F p
    have restore:secondIds F t=i:=by rw [second_id,Equiv.apply_symm_apply]
    rw [show (secondIds F).symm i=t from (secondIds F).symm_apply_eq.mpr restore.symm]
    change rename num (if 1<count F u then [[(t,false),(rotate F t,true)]] else [])=occ F i
    by_cases multi:1<count F u
    · rw [if_pos multi,occ,if_pos multi];change [[((secondIds F t).val,false),((secondIds F (rotate F t)).val,true)]]=_;rw [restore,next_]
      change [[(i.val,false),(dest F u (PermissionExposedCompactRank.rank (flag F u) ((numbering F) ((numbering F).symm i)).val+1),true)]]=_
      rw [Equiv.apply_symm_apply]
    · rw [if_neg multi,occ,if_neg multi];rfl
  change (List.ofFn (fun j=>block F (o.rows_.symm j))).flatten.map _=_
  rw [List.map_flatten,List.map_ofFn];apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_ofFn];exact (sameLength (secondIds F)).symm
  · intro i hi hj;rw [List.getElem_ofFn,List.getElem_ofFn]
    exact row_ ⟨i,by simpa only [List.length_ofFn] using hj⟩
#print axioms source_
end Paper7.GlobalParitySecondTargets
end

