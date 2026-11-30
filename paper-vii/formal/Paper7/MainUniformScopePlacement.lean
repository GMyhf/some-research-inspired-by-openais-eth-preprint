import Paper7.MainUniformScopeOriginal

/-! Natural occurrence order assigns the copy number within each joint
label fiber. A directory cell is occupied exactly once. The owner
in the cell is the original occurrence's variable. -/
noncomputable section
namespace Paper7.MainUniform.Scope.Source
open MainLayout NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

def Size (c:Source):ℕ:=c.words*c.words
def code (c:Source):Label (Fin c.Q) (Fin c.r)≃Fin c.Size:=
  ((Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)).trans finProdFinEquiv
def label (c:Source) (i:Fin c.I):Label (Fin c.Q) (Fin c.r):=joint c.var c.fac c.vgroup c.fgroup i
def wordPair (c:Source) (i:Fin c.I):Fin c.words×Fin c.words:=
  (c.db.labels (finSumFinEquiv (.inl (c.var i))),c.db.labels (finSumFinEquiv (.inr (c.fac i))))
def labelID (c:Source) (i:Fin c.I):Fin c.Size:=finProdFinEquiv (c.wordPair i)

theorem code_id (c:Source) (i:Fin c.I):c.code (c.label i)=c.labelID i:=by
  let words:=c.wordPair i
  have var_:(fun t=>((c.label i) t).1)=(finFunctionFinEquiv.symm words.1:Fin c.Q→Fin c.r):=by
    funext t;exact variable_group c (c.var i) t
  have fac_:(fun t=>((c.label i) t).2)=(finFunctionFinEquiv.symm words.2:Fin c.Q→Fin c.r):=by
    funext t
    change c.fgroup (c.fac i) t=_
    rw [fgroup,factor_group,repair,if_pos ⟨i,rfl⟩];rfl
  change finProdFinEquiv (finFunctionFinEquiv (fun t=>((c.label i) t).1),finFunctionFinEquiv (fun t=>((c.label i) t).2))=finProdFinEquiv words
  rw [var_,fac_,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def earlier (c:Source) (u:Fin c.Size) (j:ℕ):Finset (Fin c.I):=Finset.univ.filter (fun i=>i.val<j ∧ c.labelID i=u)
def position (c:Source) (i:Fin c.I):ℕ:=(c.earlier (c.labelID i) i.val).card
def copies (c:Source):ℕ:=2*c.I/c.Size

theorem strict_count (c:Source) (i j:Fin c.I) (lt_:i.val<j.val) (code_:c.labelID i=c.labelID j):
    c.position i<c.position j:=by
  unfold position;rw [code_]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  have sub:c.earlier (c.labelID j) i.val⊆c.earlier (c.labelID j) j.val:=by
    intro k hk
    simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact ⟨hk.1.trans lt_,hk.2⟩
  refine ⟨sub,?_⟩
  intro same
  have hit:i∈c.earlier (c.labelID j) j.val:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_,code_⟩
  rw [←same] at hit
  exact (Nat.lt_irrefl _ ) (Finset.mem_filter.mp hit).2.1

theorem unique (c:Source) (i j:Fin c.I) (u:c.labelID i=c.labelID j) (k:c.position i=c.position j):i=j:=by
  rcases lt_trichotomy i.val j.val with left|eq_|right
  · have:=strict_count c i j left u;omega
  · exact Fin.ext eq_
  · have:=strict_count c j i right u.symm;omega

theorem before_end (c:Source) (i:Fin c.I):
    c.position i<multiplicity c.var c.fac c.vgroup c.fgroup (c.label i):=by
  change (c.earlier (c.labelID i) i.val).card<Fintype.card {j:Fin c.I // c.label j=c.label i}
  rw [Fintype.card_subtype]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    have eq_:= (Finset.mem_filter.mp hj).2.2
    rw [←code_id,←code_id] at eq_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.code.injective eq_⟩
  · intro eq_
    have hit:i∈Finset.univ.filter (fun j=>c.label j=c.label i):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    rw [←eq_] at hit
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hit).2.1

def present (c:Source) (k:ℕ) (u:Fin c.Size) (i:Fin c.I):Prop:=c.position i=k ∧ c.labelID i=u
instance (c:Source) (k:ℕ) (u:Fin c.Size) (i:Fin c.I):Decidable (c.present k u i):=inferInstanceAs (Decidable (_ ∧ _))

def cell (c:Source) (k:ℕ) (u:Fin c.Size):Option (Fin c.V):=
  if h:∃i,c.present k u i then some (c.var h.choose) else none
def ownerNumber (c:Source) (k:ℕ) (u:Fin c.Size):ℕ:=
  ∑i:Fin c.I,if c.present k u i then (c.var i).val+1 else 0

theorem number (c:Source) (k:ℕ) (u:Fin c.Size):c.ownerNumber k u=Table.optionCode (c.cell k u):=by
  by_cases h:∃i,c.present k u i
  · let i:=h.choose
    have yes:c.present k u i:=h.choose_spec
    have single (j:Fin c.I):c.present k u j ↔ j=i:=by
      constructor
      · intro a
        exact unique c _ _ (a.2.trans yes.2.symm) (a.1.trans yes.1.symm)
      · rintro rfl;exact yes
    rw [cell,dif_pos h,ownerNumber]
    simp only [single,Finset.sum_ite_eq',Finset.mem_univ,if_true,Table.optionCode,i]
  · rw [cell,dif_neg h]
    exact Finset.sum_eq_zero (fun i _=>if_neg (fun yes=>h ⟨i,yes⟩))

theorem cell_self (c:Source) (i:Fin c.I):c.cell (c.position i) (c.labelID i)=some (c.var i):=by
  have h:∃j,c.present (c.position i) (c.labelID i) j:=⟨i,rfl,rfl⟩
  rw [cell,dif_pos h]
  exact congrArg (fun j=>some (c.var j)) (unique c h.choose i h.choose_spec.2 h.choose_spec.1)

theorem cell_match (c:Source) (k:ℕ) (u:Fin c.Size) (v:Fin c.V) (hit:c.cell k u=some v):
    ∃i,c.present k u i ∧ c.var i=v:=by
  unfold cell at hit;split at hit
  next yes=>exact ⟨yes.choose,yes.choose_spec,Option.some.inj hit⟩
  next no=>contradiction

end Paper7.MainUniform.Scope.Source
#print axioms Paper7.MainUniform.Scope.Source.before_end
#print axioms Paper7.MainUniform.Scope.Source.number
