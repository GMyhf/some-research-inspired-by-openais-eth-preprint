import Paper7.DNNFRectangles

/-! Forget auxiliary literals on a genuine shared decomposable DAG. At an
AND the two local witnesses are merged on disjoint syntactic supports. -/

namespace Paper7.DNNF

variable {V W : Type} [DecidableEq V] [DecidableEq W] {g : ℕ}

def Gate.forget : Gate (V ⊕ W) I → Gate V I
  | .lit (.inl v) b => .lit v b
  | .lit (.inr _) _ => .const true
  | .const b => .const b
  | .branch op f => .branch op f

def DAG.project (D : DAG (V ⊕ W) g) : DAG V g where
  node i := (D.node i).forget
  root := D.root

theorem DAG.project_scope (D : DAG (V ⊕ W) g) (i : Fin g) (v : V) :
    v ∈ D.project.scope i ↔ Sum.inl v ∈ D.scope i := by
  rw [DAG.scope.eq_1 D.project i,DAG.scope.eq_1 D i]
  simp only [project]
  cases hn : D.node i with
  | const b => simp [Gate.forget,Gate.scope]
  | lit j b => cases j <;> simp [Gate.forget,Gate.scope]
  | branch op f =>
    simp only [Gate.forget,Gate.scope,Finset.mem_union]
    exact or_congr (D.project_scope (down i (f false)) v) (D.project_scope (down i (f true)) v)
termination_by i.val
decreasing_by all_goals exact (f _).isLt

theorem DAG.project_decomp (D : DAG (V ⊕ W) g) (hD : D.Decomp) : D.project.Decomp := by
  intro i f hg
  have ho : D.node i=.branch true f := by
    change (D.node i).forget=.branch true f at hg
    cases h : D.node i with
    | const b => simp [h,Gate.forget] at hg
    | lit j b => cases j <;> simp [h,Gate.forget] at hg
    | branch op k => simpa [h,Gate.forget] using hg
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  exact Finset.disjoint_left.mp (hD i f ho) ((D.project_scope _ v).mp hv) ((D.project_scope _ v).mp hv')

def mergeWitness (S : Finset (V ⊕ W)) (u z : W → Bool) (w : W) :=
  if Sum.inr w ∈ S then u w else z w

theorem merge_left (S T : Finset (V ⊕ W)) (h : T⊆S) (x : V→Bool) (u z : W→Bool)
    (v : V ⊕ W) (hv : v∈T) :
    Sum.elim x u v=Sum.elim x (mergeWitness S u z) v := by
  cases v with
  | inl => rfl
  | inr w => simp [mergeWitness,h hv]

theorem merge_right (S T : Finset (V ⊕ W)) (h : Disjoint S T) (x : V→Bool) (u z : W→Bool)
    (v : V ⊕ W) (hv : v∈T) :
    Sum.elim x z v=Sum.elim x (mergeWitness S u z) v := by
  cases v with
  | inl => rfl
  | inr w =>
    have hn : Sum.inr w ∉ S := fun hs => Finset.disjoint_left.mp h hs hv
    simp [mergeWitness,hn]

theorem DAG.project_sem (D : DAG (V ⊕ W) g) (hD : D.Decomp) (i : Fin g) (x : V → Bool) :
    D.project.sem x i ↔ ∃ y : W → Bool, D.sem (Sum.elim x y) i := by
  have eq (y : W→Bool) := DAG.sem.eq_1 D (Sum.elim x y) i
  rw [DAG.sem.eq_1 D.project x i]
  simp_rw [eq]
  change (D.node i).forget.sem x _ ↔ _
  cases hi : D.node i with
  | const b => simp [Gate.forget,Gate.sem]
  | lit u b =>
    cases u with
    | inl j => simp [Gate.forget,Gate.sem]
    | inr w =>
      simp only [Gate.forget,Gate.sem,Sum.elim_inr]
      exact ⟨fun _ => ⟨fun _ => b,rfl⟩,fun _ => trivial⟩
  | branch op f =>
    simp only [Gate.forget]
    cases op
    · change (∃ b, D.project.sem x (down i (f b))) ↔ ∃ y b, D.sem (Sum.elim x y) (down i (f b))
      constructor
      · rintro ⟨b,h⟩
        obtain ⟨y,hy⟩ := (D.project_sem hD (down i (f b)) x).1 h
        exact ⟨y,b,hy⟩
      · rintro ⟨y,b,hy⟩
        exact ⟨b,(D.project_sem hD (down i (f b)) x).2 ⟨y,hy⟩⟩
    · change (∀ b, D.project.sem x (down i (f b))) ↔ ∃ y, ∀ b, D.sem (Sum.elim x y) (down i (f b))
      constructor
      · intro h
        obtain ⟨y₀,h₀⟩ := (D.project_sem hD (down i (f false)) x).1 (h false)
        obtain ⟨y₁,h₁⟩ := (D.project_sem hD (down i (f true)) x).1 (h true)
        let S := D.scope (down i (f false))
        refine ⟨mergeWitness S y₀ y₁,?_⟩
        intro b
        cases b
        · exact (D.congr_sem _ _ _ (merge_left S S subset_rfl x y₀ y₁)).mp h₀
        · exact (D.congr_sem _ _ _ (merge_right S _ (hD i f hi) x y₀ y₁)).mp h₁
      · rintro ⟨y,hy⟩ b
        exact (D.project_sem hD (down i (f b)) x).2 ⟨y,hy b⟩
termination_by i.val
decreasing_by all_goals exact (f _).isLt

end Paper7.DNNF

#print axioms Paper7.DNNF.DAG.project_decomp
#print axioms Paper7.DNNF.DAG.project_sem
