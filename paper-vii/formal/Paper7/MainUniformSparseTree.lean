import Paper7.MainUniformSparsePick

/-! The numeric table selector has a disjoint terminal family. Each
node is charged against the original depth and rare-side potential. -/
noncomputable section
namespace Paper7.MainUniform.SparseCodes
open MainSparse
open CapacityPatternsFinite
open scoped BigOperators
variable {n:ℕ}
def build (k M:ℕ) : ℕ→Form (Fin n)→MainSparse.Tree (Fin n)
  | 0,F => .leaf F
  | t+1,F => match choose k F M with
    | none => .leaf F
    | some p => .branch (build k M t (child F p false)) (build k M t (child F p true))

theorem weighted_tree {R:Type} [AddCommMonoid R] (k M fuel:ℕ) (F:Form (Fin n)) (w:(Fin n→Bool)→R) :
    ((build k M fuel F).leaves.map (fun G => weight G w)).sum=weight F w := by
  induction fuel generalizing F with
  | zero => simp [build,MainSparse.Tree.leaves]
  | succ f ih =>
    cases h:choose k F M with
    | none => simp [build,h,MainSparse.Tree.leaves]
    | some p =>
      simp only [build,h,MainSparse.Tree.leaves,List.map_append,List.sum_append,ih,left_eq,right_eq]
      exact (weighted_partition F p.1 p.2 w).symm

theorem path_walk (k M fuel:ℕ) (initial:Form (Fin n)) (first:antichain initial) (cl:clean initial) (width:widthAtMost initial k) (mp:2≤M) {es F B} (run:SparseOrder.Walk initial M es F B)
    (x:List Bool) (hit:x∈(build k M fuel F).paths) :
    ∃more G A, SparseOrder.Walk initial M (more++es) G A ∧ more.map Event.side=x.reverse := by
  induction fuel generalizing es F B x with
  | zero =>
    have eq:x=[] := by simpa [build,MainSparse.Tree.paths] using hit
    exact ⟨[],F,B,run,by simp [eq]⟩
  | succ f ih =>
    cases hp:choose k F M with
    | none =>
      have eq:x=[] := by simpa [build,hp,MainSparse.Tree.paths] using hit
      exact ⟨[],F,B,run,by simp [eq]⟩
    | some p =>
      simp only [build,hp,MainSparse.Tree.paths,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hit
      rcases hit with rfl|⟨xs,sub,rfl⟩|⟨xs,sub,rfl⟩
      · exact ⟨[],F,B,run,rfl⟩
      · obtain ⟨more,G,A,walk,code⟩ := ih (run.step (optimal F (run.invariants first cl width mp).2.2.1 (by omega) _ hp) false) xs sub
        exact ⟨more++[record F p false],G,A,by simpa using walk,by simp [code,record]⟩
      · obtain ⟨more,G,A,walk,code⟩ := ih (run.step (optimal F (run.invariants first cl width mp).2.2.1 (by omega) _ hp) true) xs sub
        exact ⟨more++[record F p true],G,A,by simpa using walk,by simp [code,record]⟩

theorem terminals {initial:Form (Fin n)} (first:antichain initial) (cl:clean initial) {k:ℕ}
    (width:widthAtMost initial k) {M:ℕ} (m:2≤M) (fuel:ℕ) {es F B} (walk:SparseOrder.Walk initial M es F B)
    (budget:depthConstant k M*n≤fuel+es.length) (G:Form (Fin n)) (hit:G∈(build k M fuel F).leaves) :
    widthAtMost G k ∧ choose k G M=none := by
  induction fuel generalizing es F B with
  | zero =>
    obtain rfl : G=F := by simpa [build,MainSparse.Tree.leaves] using hit
    refine ⟨(walk.invariants first cl width m).2.2.1,?_⟩
    cases h:choose k G M with
    | none => rfl
    | some p =>
      have long := (walk.step (optimal _ (walk.invariants first cl width m).2.2.1 (by omega) _ h) false).depth_bound first cl width m
      simp only [List.length_cons,Fintype.card_fin] at long
      omega
  | succ f ih =>
    cases h:choose k F M with
    | none =>
      have eq : G=F := by simpa [build,h,MainSparse.Tree.leaves] using hit
      exact eq ▸ ⟨(walk.invariants first cl width m).2.2.1,h⟩
    | some p =>
      simp only [build,h,MainSparse.Tree.leaves,List.mem_append] at hit
      rcases hit with he|he
      · exact ih (walk.step (optimal _ (walk.invariants first cl width m).2.2.1 (by omega) _ h) false) (by simp; omega) he
      · exact ih (walk.step (optimal _ (walk.invariants first cl width m).2.2.1 (by omega) _ h) true) (by simp; omega) he

def sparsify (F:Form (Fin n)) (k M:ℕ) := build k M (depthConstant k M*n) (normalize F)

theorem sparsify_leaf (F:Form (Fin n)) (k M:ℕ) (m:2≤M) (positive:0<k) (w:widthAtMost F k)
    (G:Form (Fin n)) (hit:G∈(sparsify F k M).leaves) (v:Fin n) :
    occurrence G (v,false)+occurrence G (v,true)≤4*M^(k-1) := by
  have init := @SparseOrder.Walk.start (Fin n) _ (normalize F) M
  obtain ⟨w',stop⟩ := terminals (minimal_antichain _) (normalized_clean F) (normalized_width w)
    m _ init (by simp) G hit
  exact leaf_variable G k M m positive w' (stopped G w' (by omega) stop) v

theorem sparsify_value {R:Type} [AddCommMonoid R] (F:Form (Fin n)) (k M:ℕ) (w:(Fin n→Bool)→R) :
    ((sparsify F k M).leaves.map (fun G => weight G w)).sum=weight F w := by
  unfold sparsify
  rw [weighted_tree]
  classical
  apply Finset.sum_congr rfl
  intro x _
  rw [propext (normalize_models F x)]

theorem sparsify_path (F:Form (Fin n)) (k M:ℕ) (m:2≤M) (w:widthAtMost F k)
    (x:List Bool) (hit:x∈(sparsify F k M).paths) :
    x.length≤depthConstant k M*n ∧ M*x.countP id≤rareConstant k*n := by
  obtain ⟨more,G,A,walk,eq⟩ := path_walk k M _ (normalize F) (minimal_antichain _) (normalized_clean F) (normalized_width w) m SparseOrder.Walk.start x hit
  simp only [List.append_nil] at walk
  have depth := walk.depth_bound (minimal_antichain _) (normalized_clean F) (normalized_width w) m
  have few := walk.rare_bound (minimal_antichain _) (normalized_clean F) (normalized_width w) m
  have size := congrArg List.length eq
  simp only [List.length_map,List.length_reverse] at size
  have heavy := congrArg (List.countP id) eq
  simp only [List.countP_map,List.countP_reverse,Function.id_comp] at heavy
  exact ⟨by simpa only [Fintype.card_fin,size] using depth,by simpa [rare,heavy] using few⟩

theorem sparsify_exponent (F:Form (Fin n)) (k M a d:ℕ)
    (k2:2≤k) (m:2≤M) (den:0<d) (large:rareConstant k≤M) (width:widthAtMost F k)
    (test:rareConstant k*Nat.clog 2 (4*depthConstant k M*M)*d≤a*M) :
    (sparsify F k M).nodes≤4*(depthConstant k M*n+1)*2^(a*n/d) := by
  let C := depthConstant k M
  let G := rareConstant k
  let L := G*n/M
  let H := Nat.clog 2 (4*C*M)
  obtain ⟨c0,g0⟩ := constants_positive k M k2
  have vol := finite_volume C G n M c0 g0 (by omega) large
  have cost := nodes_code_bound (sparsify F k M) (C*n) L (fun x hx=>by
    have h:=sparsify_path F k M m width x hx
    exact ⟨h.1,(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using h.2)⟩)
  change _≤(C*n+1)*volume (C*n) L at cost
  have l : L*M≤G*n := Nat.div_mul_le_self .. 
  have bits : H*L≤a*n/d := by
    apply (Nat.le_div_iff_mul_le den).mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<M)
    calc
      _ = (H*d)*(L*M) := by ring
      _ ≤ H*d*(G*n) := Nat.mul_le_mul_left _ l
      _ = (G*H*d)*n := by ring
      _ ≤ (a*M)*n := Nat.mul_le_mul_right _ test
      _ = _ := by ring
  have bnd : (4*C*M)^L≤2^(a*n/d) := by
    calc
      _ ≤ (2^H)^L := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _
      _ = 2^(H*L) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) bits
  apply (cost.trans (Nat.mul_le_mul_left _ vol)).trans
  calc
    _ = 4*(C*n+1)*(4*C*M)^L := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bnd

theorem nodes (F:Form (Fin n)) (k t:ℕ) (k2:2≤k) (w:widthAtMost F k):
    (sparsify F k (parameter k t)).nodes≤4*(depthConstant k (parameter k t)*n+1)*2^(n/2^t):=by
  obtain ⟨m,g,h⟩:=parameter_test k t
  simpa using sparsify_exponent F k (parameter k t) 1 (2^t) k2 m (pow_pos (by decide) _) g w (by simpa using h)
end Paper7.MainUniform.SparseCodes
#print axioms Paper7.MainUniform.SparseCodes.sparsify_leaf
#print axioms Paper7.MainUniform.SparseCodes.sparsify_value
#print axioms Paper7.MainUniform.SparseCodes.nodes
