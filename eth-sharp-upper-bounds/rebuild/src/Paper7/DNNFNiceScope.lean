import Paper7.DNNFNiceTable

namespace Paper7.DNNF

variable {V A : Type} [DecidableEq V] {N w : ℕ}

def Gate.supported (U : A→Finset V) (S : Finset V) : Gate V A → Prop
  | .lit v _ => v∈S
  | .const _ => True
  | .branch _ f => ∀ b, U (f b) ⊆ S

theorem GateTable.scope_bound (P : GateTable V A N) (U : A→Finset V)
    (hU : ∀ a, (P.node a).supported U (U a)) (a : A) : P.dag.scope (P.code a)⊆U a := by
  have h := hU a
  rw [P.scope_at]
  cases hg : P.node a with
  | const c => exact Finset.empty_subset _
  | lit v s => exact Finset.singleton_subset_iff.mpr (by simpa only [hg,Gate.supported] using h)
  | branch op f =>
    simp only [hg,Gate.supported] at h
    exact Finset.union_subset ((P.scope_bound U hU (f false)).trans (h false))
      ((P.scope_bound U hU (f true)).trans (h true))
termination_by (P.code a).val
decreasing_by all_goals exact P.earlier a op f hg _

def Nice.carrier (T : Nice V N) (a : Addr N w) := T.owned a.1.1

theorem Nice.cell_supported (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (a : Addr N w) :
    (T.cell hw a).supported T.carrier (T.carrier a) := by
  classical
  rcases a with ⟨⟨i,k⟩,p⟩
  by_cases allowed : T.decode hw i k∈T.rows i <;>
    cases h : T.step i <;> cases p <;>
    simp [cell,h,allowed,Gate.supported,pair,carrier,entry,childAddr]
  all_goals rw [Nice.owned.eq_1 T i,h]
  all_goals simp [BagStep.owned]

def Nice.support (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (a : Addr N w) :=
  (T.table hw).dag.scope ((T.table hw).code a)

theorem Nice.support_le (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (a : Addr N w) :
    T.support hw a⊆T.carrier a :=
  (T.table hw).scope_bound T.carrier (T.cell_supported hw) a

theorem Nice.support_eq (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (a : Addr N w) :
    T.support hw a=(T.cell hw a).scope (T.support hw) := (T.table hw).scope_at a

theorem Nice.table_decomp (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (valid : T.Valid) :
    (T.table hw).dag.Decomp := by
  apply GateTable.decomp
  rintro ⟨⟨i,k⟩,p⟩ f he
  change T.cell hw _=.branch true f at he
  change Disjoint (T.support hw (f false)) (T.support hw (f true))
  have hv := valid i
  cases h : T.step i with
  | leaf => by_cases allowed : T.decode hw i k∈T.rows i <;> cases p <;> simp [cell,h,allowed] at he
  | pass j => by_cases allowed : T.decode hw i k∈T.rows i <;> cases p <;> simp [cell,h,allowed] at he
  | forget v j =>
    simp only [h] at hv
    have child (b : Bool) : T.support hw (T.childAddr hw i k j b)⊆T.owned (down i j) := T.support_le hw _
    by_cases allowed : T.decode hw i k∈T.rows i <;> cases p <;> simp [cell,h,allowed] at he
    all_goals subst f
    all_goals change Disjoint (T.support hw (entry i k _)) (T.support hw (T.childAddr hw i k j _))
    all_goals rw [T.support_eq hw (entry i k _)]
    all_goals simp only [cell,entry,h,Gate.scope,Finset.disjoint_singleton_left]
    all_goals exact fun mem => hv.2 (child _ mem)
  | join j z =>
    simp only [h] at hv
    by_cases allowed : T.decode hw i k∈T.rows i <;> cases p <;> simp [cell,h,allowed] at he
    subst f
    exact hv.2.2.mono (T.support_le hw _) (T.support_le hw _)

end Paper7.DNNF

#print axioms Paper7.DNNF.Nice.table_decomp
