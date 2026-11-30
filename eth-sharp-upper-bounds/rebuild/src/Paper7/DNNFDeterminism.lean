import Paper7.DNNFProjection

/-! Trim dead contexts and prove deterministic projection under global witness
uniqueness. The graft uses a shared original context on both possible witnesses. -/

namespace Paper7.DNNF

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W] {g : ℕ}

def DAG.Deterministic (D : DAG A g) := ∀ (i : Fin g) (f : Bool→Fin i.val),
    D.node i=.branch false f → ∀ q, ¬(D.sem q (down i (f false)) ∧ D.sem q (down i (f true)))

def DAG.Live (D : DAG A g) (i : Fin g) := ∃ q, Context D q D.root i

def DAG.mask (D : DAG A g) (p : Fin g→Prop) [DecidablePred p] : DAG A g where
  node i := if p i then D.node i else .const false
  root := D.root

omit [DecidableEq A] in
theorem DAG.mask_sem_le (D : DAG A g) (p : Fin g→Prop) [DecidablePred p]
    (q : A→Bool) (i : Fin g) (hq : (D.mask p).sem q i) : D.sem q i := by
  rw [DAG.sem.eq_1 (D.mask p) q i] at hq
  rw [DAG.sem.eq_1 D q i]
  by_cases hp : p i
  · simp only [mask,hp,if_pos] at hq
    cases hi : D.node i with
    | lit v b => simpa only [hi] using hq
    | const b => simpa only [hi] using hq
    | branch op f =>
      simp only [hi] at hq
      cases op
      · obtain ⟨b,hb⟩ := hq
        exact ⟨b,D.mask_sem_le p q (down i (f b)) hb⟩
      · intro b
        exact D.mask_sem_le p q (down i (f b)) (hq b)
  · simp [mask,hp,Gate.sem] at hq
termination_by i.val
decreasing_by all_goals exact (f b).isLt

theorem DAG.mask_scope_le (D : DAG A g) (p : Fin g→Prop) [DecidablePred p]
    (i : Fin g) : (D.mask p).scope i ⊆ D.scope i := by
  rw [DAG.scope.eq_1 (D.mask p) i,DAG.scope.eq_1 D i]
  by_cases hp : p i
  · simp only [mask,hp,if_pos]
    cases hi : D.node i with
    | lit => exact subset_rfl
    | const => exact subset_rfl
    | branch op f =>
      exact Finset.union_subset_union (D.mask_scope_le p (down i (f false))) (D.mask_scope_le p (down i (f true)))
  · simp [mask,hp,Gate.scope]
termination_by i.val
decreasing_by all_goals exact (f _).isLt

theorem DAG.mask_decomp (D : DAG A g) (hD : D.Decomp) (p : Fin g→Prop) [DecidablePred p] :
    (D.mask p).Decomp := by
  intro i f hi
  by_cases hp : p i
  · simp only [mask,hp,if_pos] at hi
    exact (hD i f hi).mono (D.mask_scope_le p _) (D.mask_scope_le p _)
  · simp [mask,hp] at hi

omit [DecidableEq A] in
theorem DAG.live_sem (D : DAG A g) [DecidablePred D.Live] (i : Fin g) (q : A→Bool)
    (hc : Context D q D.root i) (ha : D.sem q i) : (D.mask D.Live).sem q i := by
  have hl : D.Live i := ⟨q,hc⟩
  rw [DAG.sem.eq_1 (D.mask D.Live) q i]
  simp only [mask,hl,if_pos]
  rw [DAG.sem.eq_1 D q i] at ha
  cases hi : D.node i with
  | const b => simpa only [hi] using ha
  | lit v b => simpa only [hi] using ha
  | branch op f =>
    simp only [hi] at ha
    cases op
    · obtain ⟨b,h⟩ := ha
      exact ⟨b,D.live_sem (down i (f b)) q (hc.append (.step b hi (by simp) (.here _))) h⟩
    · intro b
      exact D.live_sem (down i (f b)) q (hc.append (.step b hi (fun _ => ha (!b)) (.here _))) (ha b)
termination_by i.val
decreasing_by all_goals exact (f b).isLt

omit [DecidableEq V] [DecidableEq W] in
theorem DAG.mask_project (D : DAG (V ⊕ W) g) (p : Fin g→Prop) [DecidablePred p] :
    (D.mask p).project = D.project.mask p := by
  cases D with
  | mk nodes root =>
    unfold mask project
    congr 1
    funext i
    by_cases hp : p i <;> simp [hp,Gate.forget]

def UniqueWitness (D : DAG (V ⊕ W) g) := ∀ (x : V→Bool) (y z : W→Bool),
    D.sem (Sum.elim x y) D.root → D.sem (Sum.elim x z) D.root → y=z

omit [DecidableEq V] [DecidableEq W] in
theorem unique_assign {D : DAG (V ⊕ W) g} (hu : UniqueWitness D) {a b : (V ⊕ W)→Bool}
    (he : ∀ v, a (.inl v)=b (.inl v)) (ha : D.sem a D.root) (hb : D.sem b D.root) : a=b := by
  let x := fun v => a (.inl v)
  let y := fun w => a (.inr w)
  let z := fun w => b (.inr w)
  have ea : Sum.elim x y=a := funext (fun v => by cases v <;> rfl)
  have eb : Sum.elim x z=b := funext (fun v => by cases v with | inl j => exact he j | inr => rfl)
  rw [← ea] at ha
  rw [← eb] at hb
  have h := hu x y z ha hb
  exact ea.symm.trans ((congrArg (Sum.elim x) h).trans eb)

theorem projected_live_det (D : DAG (V ⊕ W) g) (hd : D.Decomp) (det : D.Deterministic)
    (uniq : UniqueWitness D) {i : Fin g} (live : D.Live i) {f : Bool→Fin i.val}
    (hi : D.node i=.branch false f) (x : V→Bool) :
    ¬(D.project.sem x (down i (f false)) ∧ D.project.sem x (down i (f true))) := by
  obtain ⟨q,hq⟩ := live
  rintro ⟨hl,hr⟩
  obtain ⟨yl,hsL⟩ := (D.project_sem hd _ x).mp hl
  obtain ⟨yr,hsR⟩ := (D.project_sem hd _ x).mp hr
  let withLocal (y : W→Bool) := mix (D.scope i) (Sum.elim x y) q
  have ctx (y) : Context D (withLocal y) D.root i :=
    hq.transfer hd (fun v hv => by simp [withLocal,mix,hv])
  have kid (y : W→Bool) (b : Bool) (h : D.sem (Sum.elim x y) (down i (f b))) :
      D.sem (withLocal y) (down i (f b)) :=
    (D.congr_sem _ _ _ (fun v hv => by simp [withLocal,mix,D.scope_kid hi b hv])).mp h
  have accepts (y : W→Bool) (b : Bool) (h : D.sem (withLocal y) (down i (f b))) :
      D.sem (withLocal y) D.root := by
    apply (ctx y).graft
    rw [DAG.sem.eq_1 D (withLocal y) i,hi]
    exact ⟨b,h⟩
  have hl' := kid yl false hsL
  have hr' := kid yr true hsR
  have he : withLocal yl = withLocal yr := unique_assign uniq
    (fun v => by simp [withLocal,mix]) (accepts yl false hl') (accepts yr true hr')
  rw [← he] at hr'
  exact det i f hi _ ⟨hl',hr'⟩

/-- The circuit has exactly the original number of positions. Unreachable
positions are replaced by a false gate. -/
theorem unique_deterministic_projection (D : DAG (V ⊕ W) g) (hd : D.Decomp)
    (det : D.Deterministic) (uniq : UniqueWitness D) :
    ∃ C : DAG V g, C.Decomp ∧ C.Deterministic ∧
      ∀ x, C.sem x C.root ↔ ∃ y : W→Bool, D.sem (Sum.elim x y) D.root := by
  classical
  let p := D.Live
  refine ⟨D.project.mask p,D.project.mask_decomp (D.project_decomp hd) p,?_,?_⟩
  · intro i f hi x hx
    by_cases live : p i
    · simp only [DAG.mask,live,if_pos,DAG.project] at hi
      have orig : D.node i=.branch false f := by
        cases h : D.node i with
        | const c => simp [h,Gate.forget] at hi
        | lit k b => cases k <;> simp [h,Gate.forget] at hi
        | branch op k => simpa [h,Gate.forget] using hi
      exact projected_live_det D hd det uniq live orig x
        ⟨D.project.mask_sem_le p x _ hx.1,D.project.mask_sem_le p x _ hx.2⟩
    · simp [DAG.mask,live] at hi
  · intro x
    rw [← D.mask_project p]
    apply ((D.mask p).project_sem (D.mask_decomp hd p) D.root x).trans
    apply exists_congr
    intro y
    exact ⟨D.mask_sem_le p _ _,D.live_sem D.root _ (.here _)⟩

end Paper7.DNNF

#print axioms Paper7.DNNF.projected_live_det
#print axioms Paper7.DNNF.unique_deterministic_projection
