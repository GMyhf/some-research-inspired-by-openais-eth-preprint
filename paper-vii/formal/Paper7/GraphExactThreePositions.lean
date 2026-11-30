import Paper7.GraphExactThreeNamedWork

/-! Both directions of chronological position numbering, with measured row
scans. Empty clauses cost a visit but contribute no names. -/
namespace Paper7.GraphExactThree.NumberWork
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionOrderedClonePaths PermissionOrderedCloneFormula
variable {n:ℕ}

def ownerAt : (F:CNF (Fin n))→Fin (total F)→Run (Fin n)
  | [],i=>i.elim0
  | c::F,i=>match (finSumFinEquiv (m:=c.length) (n:=total F)).symm i with
    | .inl j=>let r:=get c j;⟨r.value.1,r.work+c.length+2⟩
    | .inr j=>let r:=ownerAt F j;⟨r.value,r.work+c.length+2⟩

theorem ownerAt_spec (F:CNF (Fin n)) (i:Fin (total F)):
    (ownerAt F i).value=owner_ F i ∧ (ownerAt F i).work≤2*(total F+F.length+1):=by
  induction F with
  | nil=>exact i.elim0
  | cons c F ih=>
    obtain ⟨a,rfl⟩:=(finSumFinEquiv (m:=c.length) (n:=total F)).surjective i
    have back (z:Fin c.length⊕Fin (total F)):
        (numbering (c::F)).symm (finSumFinEquiv z)=
        (first c F).symm (((Equiv.refl _).sumCongr (numbering F)).symm z):=by
      apply (numbering (c::F)).injective
      rw [Equiv.apply_symm_apply]
      change _=finSumFinEquiv (((Equiv.refl _).sumCongr (numbering F)) (first c F ((first c F).symm _)))
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply];rfl
    cases a with
    | inl j=>
      have get_:=get_spec c j
      simp only [ownerAt,Equiv.symm_apply_apply,get_.1,get_.2]
      refine ⟨?_,?_⟩
      · exact (congrArg (owner (c::F)) (back (.inl j))).symm
      · change _≤2*(c.length+total F+(F.length+1)+1);omega
    | inr j=>
      obtain ⟨value,bound⟩:=ih j
      simp only [ownerAt,Equiv.symm_apply_apply,value]
      refine ⟨?_,?_⟩
      · exact (congrArg (owner (c::F)) (back (.inr j))).symm
      · change _≤2*(c.length+total F+(F.length+1)+1);omega

def positionAt {V:Type} : (F:CNF V)→Position F→Run (Fin (total F))
  | [],p=>p.1.elim0
  | c::F,p=>match first c F p with
    | .inl j=>⟨Fin.castAdd _ j,1⟩
    | .inr q=>let r:=positionAt F q;⟨Fin.natAdd c.length r.value,r.work+c.length+2⟩
theorem positionAt_spec {V:Type} (F:CNF V) (p:Position F):
    (positionAt F p).value=numbering F p ∧ (positionAt F p).work≤total F+2*F.length+1:=by
  induction F with
  | nil=>exact p.1.elim0
  | cons c F ih=>
    obtain ⟨a,rfl⟩:=(first c F).symm.surjective p
    cases a with
    | inl j=>
      simp only [positionAt,numbering,Equiv.apply_symm_apply,Equiv.trans_apply,Equiv.sumCongr_apply,
        Sum.map_inl,Equiv.refl_apply]
      exact ⟨rfl,by omega⟩
    | inr q=>
      obtain ⟨ev,fee⟩:=ih q
      simp only [positionAt,numbering,Equiv.apply_symm_apply,Equiv.trans_apply,Equiv.sumCongr_apply,
        Sum.map_inr,ev]
      exact ⟨rfl,by change _≤c.length+total F+2*(F.length+1)+1;omega⟩

def tipAt {h:ℕ} (f:Fin h→Run (Fin n)) (v:Fin n):ℕ→Run (Site n h)
  | 0=>⟨anchor v,1⟩
  | j+1=>if hj:j<h then
      let a:=f ⟨j,hj⟩
      if a.value=v then ⟨leaf ⟨j,hj⟩,a.work+2⟩ else
        let b:=tipAt f v j
        ⟨b.value,b.work+a.work+2⟩
    else let b:=tipAt f v j;⟨b.value,b.work+1⟩

theorem tipAt_spec {h:ℕ} (f:Fin h→Run (Fin n)) (o:Fin h→Fin n) (b:ℕ)
    (spec:∀i,(f i).value=o i ∧ (f i).work≤b) (v:Fin n) (j:ℕ):
    (tipAt f v j).value=tip o v j ∧ (tipAt f v j).work≤1+j*(b+2):=by
  induction j with
  | zero=>exact ⟨rfl,by simp [tipAt]⟩
  | succ j ih=>
    by_cases hj:j<h
    · obtain ⟨ev,fee⟩:=spec ⟨j,hj⟩
      by_cases own:o ⟨j,hj⟩=v <;> simp only [tipAt,dif_pos hj,ev,tip,own,if_true,if_false,ih.1,true_and,Nat.succ_mul] <;> omega
    · simp only [tipAt,dif_neg hj,tip,ih.1,true_and,Nat.succ_mul];omega

end Paper7.GraphExactThree.NumberWork
#print axioms Paper7.GraphExactThree.NumberWork.ownerAt_spec
#print axioms Paper7.GraphExactThree.NumberWork.tipAt_spec
