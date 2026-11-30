import Paper7.DNNFDeterminism

/-! Bottom-up satisfiability and context reachability on an indexed
decomposable DAG. The scans store earlier truth values in actual vectors.
The executable mask reads a Boolean address for each gate. -/
namespace Paper7.DNNF.OrdinaryScan

variable {V W : Type} {g : ℕ}

structure Scan (n : ℕ) where
  flags : Vector Bool n
  updates : ℕ

def scan (step : (i : Fin g) → (Fin i.val → Bool) → Bool) :
    (n : ℕ) → n ≤ g → Scan n
  | 0, _ => ⟨Vector.replicate 0 false,0⟩
  | n+1, h =>
    let prev := scan step n (Nat.le_trans (Nat.le_succ n) h)
    let next := step ⟨n,h⟩ (fun j => prev.flags[j.val])
    ⟨prev.flags.push next,prev.updates+1⟩

theorem scan_updates (step : (i : Fin g) → (Fin i.val → Bool) → Bool)
    (n : ℕ) (h : n ≤ g) : (scan step n h).updates = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan, ih]

theorem scan_value (step : (i : Fin g) → (Fin i.val → Bool) → Bool)
    (v : Fin g → Bool) (eq : ∀ i, step i (fun j => v (down i j)) = v i)
    (n : ℕ) (h : n ≤ g) (i : Fin n) :
    (scan step n h).flags[i.val] = v ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨k,hk⟩
    by_cases lt : k < n
    · rw [scan,Vector.getElem_push_lt lt]
      exact ih _ ⟨k,lt⟩
    · have same : k = n := by omega
      subst k
      rw [scan,Vector.getElem_push_eq]
      convert eq ⟨n,h⟩ using 1
      apply congrArg (step ⟨n,h⟩)
      funext j
      exact ih _ j

def satStep (D : DAG V g) (i : Fin g) (read : Fin i.val → Bool) : Bool :=
  match D.node i with
  | .const b => b
  | .lit _ _ => true
  | .branch true f => read (f false) && read (f true)
  | .branch false f => read (f false) || read (f true)

def satisfiable (D : DAG V g) := scan (satStep D) g le_rfl

theorem sat_branch [DecidableEq V] (D : DAG V g) (hd : D.Decomp) (i : Fin g)
    (f : Bool → Fin i.val) (node : D.node i = .branch true f) :
    (∃ x, D.sem x i) ↔ (∃ x, D.sem x (down i (f false))) ∧
      (∃ y, D.sem y (down i (f true))) := by
  constructor
  · rintro ⟨x,h⟩
    rw [DAG.sem.eq_1, node] at h
    exact ⟨⟨x,h false⟩,⟨x,h true⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    let S := D.scope (down i (f false))
    refine ⟨mix S x y, ?_⟩
    rw [DAG.sem.eq_1, node]
    intro b
    cases b
    · apply (D.congr_sem _ x _ ?_).mp hx
      intro v hv
      simp [mix,S,hv]
    · apply (D.congr_sem _ y _ ?_).mp hy
      intro v hv
      have out : v ∉ S := fun mem => Finset.disjoint_left.mp (hd i f node) mem hv
      simp only [mix,if_neg out]

theorem sat_correct [DecidableEq V] (D : DAG V g) (hd : D.Decomp) (i : Fin g) :
    (satisfiable D).flags[i.val] = true ↔ ∃ x, D.sem x i := by
  classical
  let v (j : Fin g) := decide (∃ x, D.sem x j)
  have eq (j : Fin g) : satStep D j (fun k => v (down j k)) = v j := by
    apply Bool.eq_iff_iff.mpr
    rw [show (v j = true) ↔ ∃ x, D.sem x j from decide_eq_true_iff]
    cases node : D.node j with
    | const b =>
      simp only [satStep,node]
      constructor
      · exact fun t => ⟨fun _ => false,by rw [DAG.sem.eq_1,node];exact t⟩
      · rintro ⟨x,h⟩; rw [DAG.sem.eq_1,node] at h; exact h
    | lit a b =>
      simp only [satStep,node,true_iff]
      exact ⟨fun _ => b,by rw [DAG.sem.eq_1,node]; rfl⟩
    | branch op f =>
      cases op
      · simp only [satStep,node,Bool.or_eq_true,v,decide_eq_true_eq]
        constructor
        · rintro (⟨x,h⟩|⟨x,h⟩)
          · exact ⟨x,by rw [DAG.sem.eq_1,node];exact ⟨false,h⟩⟩
          · exact ⟨x,by rw [DAG.sem.eq_1,node];exact ⟨true,h⟩⟩
        · rintro ⟨x,h⟩
          rw [DAG.sem.eq_1,node] at h
          obtain ⟨b,hb⟩ := h
          cases b
          · exact Or.inl ⟨x,hb⟩
          · exact Or.inr ⟨x,hb⟩
      · simpa only [satStep,node,Bool.and_eq_true,v,decide_eq_true_eq] using
          (sat_branch D hd j f node).symm
  rw [satisfiable,scan_value _ v eq g le_rfl i]
  exact decide_eq_true_iff

theorem context_agrees [DecidableEq V] (D : DAG V g) {x y : V → Bool} {i t : Fin g}
    (ctx : Context D x i t) (eq : ∀ v ∈ D.scope i, x v = y v) : Context D y i t := by
  induction ctx with
  | here => exact .here _
  | step b hi sib _ ih =>
    refine .step b hi (fun conj => ?_) (ih (fun v hv => eq v (D.scope_kid hi b hv)))
    exact (D.congr_sem _ _ _ (fun v hv => eq v (D.scope_kid hi (!b) hv))).mp (sib conj)

def reachesStep (D : DAG V g) (sat : Vector Bool g) (target i : Fin g)
    (read : Fin i.val → Bool) : Bool :=
  if i = target then true else
    match D.node i with
    | .const _ | .lit _ _ => false
    | .branch false f => read (f false) || read (f true)
    | .branch true f => (read (f false) && sat[(f true).val]) ||
        (read (f true) && sat[(f false).val])

def reaches (D : DAG V g) (sat : Vector Bool g) (target : Fin g) :=
  scan (reachesStep D sat target) g le_rfl

def accessible (D : DAG V g) (i t : Fin g) : Prop := ∃ x, Context D x i t

theorem accessible_step [DecidableEq V] (D : DAG V g) (hd : D.Decomp) (i t : Fin g)
    (ne : i ≠ t) (op : Bool) (f : Bool → Fin i.val) (node : D.node i = .branch op f) :
    accessible D i t ↔ ∃ b, accessible D (down i (f b)) t ∧
      (op = true → ∃ y, D.sem y (down i (f (!b)))) := by
  constructor
  · rintro ⟨x,ctx⟩
    cases ctx with
    | here => exact (ne rfl).elim
    | step b atGate sibling tail =>
      rw [node] at atGate
      cases atGate
      exact ⟨b,⟨x,tail⟩,fun ho => ⟨x,sibling ho⟩⟩
  · rintro ⟨b,⟨x,tail⟩,sib⟩
    cases op
    · exact ⟨x,.step b node (fun h => by contradiction) tail⟩
    · obtain ⟨y,hy⟩ := sib rfl
      let S := D.scope (down i (f b))
      refine ⟨mix S x y,.step b node (fun _ => ?_) (context_agrees D tail ?_)⟩
      · apply (D.congr_sem _ y _ ?_).mp hy
        intro v hv
        have out : v ∉ S := fun mem => Finset.disjoint_left.mp (D.disjoint_sibling hd node b) mem hv
        simp only [mix,if_neg out]
      · intro v hv
        simp [mix,S,hv]

theorem reaches_correct [DecidableEq V] (D : DAG V g) (hd : D.Decomp)
    (target i : Fin g) :
    (reaches D (satisfiable D).flags target).flags[i.val] = true ↔ accessible D i target := by
  classical
  let v (j : Fin g) := decide (accessible D j target)
  have eq (j : Fin g) : reachesStep D (satisfiable D).flags target j
      (fun k => v (down j k)) = v j := by
    apply Bool.eq_iff_iff.mpr
    rw [show (v j = true) ↔ accessible D j target from decide_eq_true_iff]
    by_cases same : j = target
    · subst j
      have self : accessible D target target := ⟨fun _ => false,.here _⟩
      simp [reachesStep,self]
    · cases node : D.node j with
      | const b =>
        simp only [reachesStep,if_neg same,node,Bool.false_eq_true,false_iff]
        rintro ⟨x,ctx⟩
        cases ctx with
        | here => exact same rfl
        | step _ atGate _ _ => simp [node] at atGate
      | lit a b =>
        simp only [reachesStep,if_neg same,node,Bool.false_eq_true,false_iff]
        rintro ⟨x,ctx⟩
        cases ctx with
        | here => exact same rfl
        | step _ atGate _ _ => simp [node] at atGate
      | branch op f =>
        rw [accessible_step D hd j target same op f node]
        have sr (k : Fin j.val) : (satisfiable D).flags[k.val] = true ↔
            ∃ x, D.sem x (down j k) := sat_correct D hd (down j k)
        cases op <;> simp [reachesStep,same,node,v,sr,Bool.exists_bool]
  rw [reaches,scan_value _ v eq g le_rfl i]
  exact decide_eq_true_iff

end Paper7.DNNF.OrdinaryScan

#print axioms Paper7.DNNF.OrdinaryScan.scan_value
#print axioms Paper7.DNNF.OrdinaryScan.sat_correct
#print axioms Paper7.DNNF.OrdinaryScan.reaches_correct
