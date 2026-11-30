import Paper7.AlgebraPermissionDiagonalMatching
import Paper7.AlgebraPermissionUniversalAuxVariables
import Paper7.AlgebraPermissionUniversalAuxClauses

/-! The actual equality tensors and signed disjunctions in the global
auxiliary file, before the selected ports are connected. -/
namespace Paper7.PermissionDiagonalRows
open Finset DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalRowForm
  PermissionDiagonalCNF PermissionDiagonalPorts
open PermissionUniversalAuxVariables (indicator two)
open PermissionUniversalAuxPorts (place)
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (g:ℕ) (x:Position (actual F g)→Bool)

theorem oldOwner (e:Position F):owner (actual F g) (port F g (.inl e))=.inl (owner F e):=
  congrArg Prod.fst (PermissionDiagonalPorts.original F g e)

theorem oldVar (v:V):PermissionUniversalRowForm.copy (owner (actual F g)) x (.inl v)=
    PermissionUniversalRowForm.copy (owner F) (fun e=>x (port F g (.inl e))) v:=by
  rw [change_ports (port F g)];unfold PermissionUniversalRowForm.copy
  apply sum_congr rfl;intro q _;apply indicator
  constructor
  · intro ok e he;exact ok (.inl e) ((oldOwner F g e).trans (congrArg Sum.inl he))
  · intro ok e he;rcases e with e|⟨i,s,t⟩
    · exact ok e (Sum.inl.inj ((oldOwner F g e).symm.trans he))
    · have bad:Sum.inr (i,s)=Sum.inl v:=(variable_ F g i s t).symm.trans he
      contradiction

theorem newVar (i:Fin g) (s:Bool):PermissionUniversalRowForm.copy (owner (actual F g)) x (.inr (i,s))=
    if x (port F g (.inr (i,s,false)))=x (port F g (.inr (i,s,true))) then 1 else 0:=by
  rw [change_ports (port F g),←two];unfold PermissionUniversalRowForm.copy
  apply sum_congr rfl;intro q _;apply indicator
  constructor
  · intro ok;exact ⟨ok _ (variable_ F g i s false),ok _ (variable_ F g i s true)⟩
  · intro ok e he;rcases e with e|⟨j,b,t⟩
    · have bad:Sum.inl (owner F e)=Sum.inr (i,s):=(oldOwner F g e).symm.trans he
      contradiction
    · have same:(j,b)=(i,s):=Sum.inr.inj ((variable_ F g j b t).symm.trans he)
      cases same;cases t;exact ok.1;exact ok.2

noncomputable def evaluated (i:Row F g):ℤ:=disj (clause F g i) (fun j=>x (occ F g ⟨i,j⟩))
theorem indexed (i:Row F g):disj (actual F g)[row F g i] (fun j=>x ⟨row F g i,j⟩)=evaluated F g x i:=by
  unfold evaluated disj;apply if_congr _ rfl rfl;rw [ok_iff,ok_iff]
  let l:=finCongr (congrArg List.length (at_row F g i).symm)
  have val (j:Fin (clause F g i).length):(actual F g)[row F g i][l j]=(clause F g i)[j]:=at_port F g ⟨i,j⟩
  constructor
  · rintro ⟨j,h⟩;obtain ⟨j,rfl⟩:=l.surjective j;rw [val] at h;exact ⟨j,h⟩
  · rintro ⟨j,h⟩;exact ⟨l j,by rw [val];exact h⟩

theorem oldClause (j:Fin F.length):evaluated F g x (.inl j)=
    disj F[j] (fun p=>x (port F g (.inl ⟨j,p⟩))):=by
  unfold evaluated;change disj (PermissionUniversalAuxCNF.copyClause Sum.inl F[j]) _=_
  rw [PermissionUniversalAuxClauses.relabel];rfl

theorem newClause (all_:∀i s t,x (port F g (.inr (i,s,t)))=false) (i:Fin g) (j:Fin 3):
    evaluated F g x (.inr (i,j))=1:=by
  unfold evaluated;change disj (PermissionUniversalAuxCNF.copyClause (aux g i) gadget[j]) _=_
  rw [PermissionUniversalAuxClauses.relabel]
  let z:Position gadget→Bool:=fun e=>x (occ F g (split F g (.inr (i,e))))
  have zero (e:Position gadget):z e=false:=by
    obtain ⟨⟨s,t⟩,rfl⟩:=place.surjective e;exact all_ i s t
  change disj gadget[j] (fun p=>z ⟨j,p⟩)=1
  simp_rw [zero];fin_cases j <;> decide

#print axioms oldVar
#print axioms newVar
#print axioms oldClause
#print axioms newClause
end Paper7.PermissionDiagonalRows
