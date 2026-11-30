import Paper7.MainSparseBudgets

/-! The computed disjoint sparsification tree, with exact weighted sum and
terminal occurrence bound. The depth budget supplies finite recursion
fuel and a path certificate proves that no live branching node is cut off. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

inductive Tree (V:Type)
  | leaf (formula:Form V)
  | branch (left right:Tree V)

def Tree.leaves : Tree V→List (Form V)
  | .leaf F => [F]
  | .branch a b => a.leaves++b.leaves

def Tree.nodes : Tree V→ℕ
  | .leaf _ => 1
  | .branch a b => 1+a.nodes+b.nodes

def Tree.paths : Tree V→Finset (List Bool)
  | .leaf _ => {[]}
  | .branch a b => insert [] ((a.paths.image (false::·))∪(b.paths.image (true::·)))

omit [DecidableEq V] in
theorem Tree.path_count (tree:Tree V) : tree.paths.card=tree.nodes := by
  induction tree with
  | leaf F => simp [Tree.paths,Tree.nodes]
  | branch a b ha hb =>
    have fresh : []∉a.paths.image (false::·)∪b.paths.image (true::·) := by simp
    have dis : Disjoint (a.paths.image (false::·)) (b.paths.image (true::·)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
      simp at hy
    rw [Tree.paths,Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      ha,hb,Tree.nodes]
    omega

noncomputable def build (M:ℕ) : ℕ→Form V→Tree V
  | 0,F => .leaf F
  | t+1,F => match pick F M with
    | none => .leaf F
    | some p => .branch (build M t (child F p false)) (build M t (child F p true))

theorem weighted_tree [Fintype V] {R:Type} [AddCommMonoid R] (M fuel:ℕ) (F:Form V) (w:(V→Bool)→R) :
    ((build M fuel F).leaves.map (fun G => weight G w)).sum=weight F w := by
  induction fuel generalizing F with
  | zero => simp [build,Tree.leaves]
  | succ f ih =>
    cases h:pick F M with
    | none => simp [build,h,Tree.leaves]
    | some p =>
      simp only [build,h,Tree.leaves,List.map_append,List.sum_append,ih,left_eq,right_eq]
      exact (weighted_partition F p.1 p.2 w).symm

theorem path_walk (M fuel:ℕ) (initial:Form V) {es F B} (run:Walk initial M es F B)
    (x:List Bool) (hit:x∈(build M fuel F).paths) :
    ∃more G A, Walk initial M (more++es) G A ∧ more.map Event.side=x.reverse := by
  induction fuel generalizing es F B x with
  | zero =>
    have eq:x=[] := by simpa [build,Tree.paths] using hit
    exact ⟨[],F,B,run,by simp [eq]⟩
  | succ n ih =>
    cases hp:pick F M with
    | none =>
      have eq:x=[] := by simpa [build,hp,Tree.paths] using hit
      exact ⟨[],F,B,run,by simp [eq]⟩
    | some p =>
      simp only [build,hp,Tree.paths,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hit
      rcases hit with rfl|⟨xs,sub,rfl⟩|⟨xs,sub,rfl⟩
      · exact ⟨[],F,B,run,rfl⟩
      · obtain ⟨more,G,A,walk,code⟩ := ih (run.step hp false) xs sub
        exact ⟨more++[record F p false],G,A,by simpa using walk,by simp [code,record]⟩
      · obtain ⟨more,G,A,walk,code⟩ := ih (run.step hp true) xs sub
        exact ⟨more++[record F p true],G,A,by simpa using walk,by simp [code,record]⟩

theorem terminals [Fintype V] {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ}
    (width:widthAtMost initial k) {M:ℕ} (m:2≤M) (fuel:ℕ) {es F B} (walk:Walk initial M es F B)
    (budget:depthConstant k M*Fintype.card V≤fuel+es.length) (G:Form V) (hit:G∈(build M fuel F).leaves) :
    widthAtMost G k ∧ pick G M=none := by
  induction fuel generalizing es F B with
  | zero =>
    obtain rfl : G=F := by simpa [build,Tree.leaves] using hit
    refine ⟨(walk.invariants first cl width m).2.2.1,?_⟩
    cases h:pick G M with
    | none => rfl
    | some p =>
      have long := (walk.step h false).depth_bound first cl width m
      simp only [List.length_cons] at long
      omega
  | succ n ih =>
    cases h:pick F M with
    | none =>
      have eq : G=F := by simpa [build,h,Tree.leaves] using hit
      exact eq ▸ ⟨(walk.invariants first cl width m).2.2.1,h⟩
    | some p =>
      simp only [build,h,Tree.leaves,List.mem_append] at hit
      rcases hit with he|he
      · exact ih (walk.step h false) (by simp; omega) he
      · exact ih (walk.step h true) (by simp; omega) he

theorem normalized_clean (F:Form V) : clean (normalize F) := by
  intro C h
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2

theorem normalized_width {F:Form V} {k:ℕ} (w:widthAtMost F k) : widthAtMost (normalize F) k := by
  intro C h
  exact w _ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

noncomputable def sparsify [Fintype V] (F:Form V) (k M:ℕ) := build M (depthConstant k M*Fintype.card V) (normalize F)

theorem sparsify_leaf [Fintype V] (F:Form V) (k M:ℕ) (m:2≤M) (positive:0<k) (w:widthAtMost F k)
    (G:Form V) (hit:G∈(sparsify F k M).leaves) (v:V) :
    occurrence G (v,false)+occurrence G (v,true)≤4*M^(k-1) := by
  have init := @Walk.start V _ (normalize F) M
  obtain ⟨w',stop⟩ := terminals (minimal_antichain _) (normalized_clean F) (normalized_width w)
    m _ init (by simp) G hit
  exact leaf_variable G k M m positive w' stop v

theorem sparsify_value [Fintype V] {R:Type} [AddCommMonoid R] (F:Form V) (k M:ℕ) (w:(V→Bool)→R) :
    ((sparsify F k M).leaves.map (fun G => weight G w)).sum=weight F w := by
  unfold sparsify
  rw [weighted_tree]
  classical
  apply Finset.sum_congr rfl
  intro x _
  rw [propext (normalize_models F x)]

theorem sparsify_path [Fintype V] (F:Form V) (k M:ℕ) (m:2≤M) (w:widthAtMost F k)
    (x:List Bool) (hit:x∈(sparsify F k M).paths) :
    x.length≤depthConstant k M*Fintype.card V ∧ M*x.countP id≤rareConstant k*Fintype.card V := by
  obtain ⟨more,G,A,walk,eq⟩ := path_walk M _ (normalize F) Walk.start x hit
  simp only [List.append_nil] at walk
  have depth := walk.depth_bound (minimal_antichain _) (normalized_clean F) (normalized_width w) m
  have few := walk.rare_bound (minimal_antichain _) (normalized_clean F) (normalized_width w) m
  have size := congrArg List.length eq
  simp only [List.length_map,List.length_reverse] at size
  have heavy := congrArg (List.countP id) eq
  simp only [List.countP_map,List.countP_reverse,Function.id_comp] at heavy
  exact ⟨size ▸ depth,by simpa [rare,heavy] using few⟩

end Paper7.MainSparse

#print axioms Paper7.MainSparse.sparsify_leaf
#print axioms Paper7.MainSparse.sparsify_value
#print axioms Paper7.MainSparse.sparsify_path
