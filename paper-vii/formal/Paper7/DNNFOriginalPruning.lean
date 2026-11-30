import Paper7.DNNFOriginalLiveness
import Paper7.DNNFOriginalCNF

/-! An explicit live-mask projection on shared gate records. A forward scan
computes satisfiability once. Each of g further scans stores the accessible
contexts for one target, so pruning performs exactly g+g² row updates. -/
namespace Paper7.DNNF.OrdinaryScan
open scoped BigOperators
variable {V W : Type} {g : ℕ}

def mark (D : DAG V g) : Scan g :=
  let sat := satisfiable D
  let columns := Vector.ofFn (fun target : Fin g => reaches D sat.flags target)
  ⟨Vector.ofFn (fun t : Fin g => columns[t.val].flags[D.root.val]),
    sat.updates + ∑ t : Fin g, columns[t.val].updates⟩

theorem mark_updates (D : DAG V g) : (mark D).updates = g + g^2 := by
  simp [mark,satisfiable,reaches,scan_updates,pow_two]

theorem mark_correct [DecidableEq V] (D : DAG V g) (hd : D.Decomp) (t : Fin g) :
    (mark D).flags[t.val] = true ↔ D.Live t := by
  simpa [mark,DAG.Live,accessible] using reaches_correct D hd t D.root

def projectWith (D : DAG (V ⊕ W) g) (flags : Vector Bool g) : DAG V g :=
  D.project.mask (fun i => flags[i.val] = true)

def projected (D : DAG (V ⊕ W) g) := projectWith D (mark D).flags

private theorem mask_congr (D : DAG V g) (p q : Fin g → Prop)
    [DecidablePred p] [DecidablePred q] (eq : ∀ i, p i ↔ q i) : D.mask p = D.mask q := by
  unfold DAG.mask
  congr 1
  funext i
  by_cases h : p i
  · simp [h,(eq i).mp h]
  · have hq : ¬ q i := fun h' => h ((eq i).mpr h')
    simp [h,hq]

theorem projected_correct [DecidableEq V] [DecidableEq W] (D : DAG (V ⊕ W) g)
    (hd : D.Decomp) (det : D.Deterministic) (uniq : UniqueWitness D) :
    (projected D).Decomp ∧ (projected D).Deterministic ∧
      ∀ x, (projected D).sem x (projected D).root ↔ ∃ y : W → Bool, D.sem (Sum.elim x y) D.root := by
  classical
  have eq : projected D = D.project.mask D.Live :=
    mask_congr D.project _ _ (mark_correct D hd)
  rw [eq]
  refine ⟨D.project.mask_decomp (D.project_decomp hd) _, ?_, ?_⟩
  · intro i f hi x hx
    by_cases live : D.Live i
    · simp only [DAG.mask,live,if_pos,DAG.project] at hi
      have orig : D.node i = .branch false f := by
        cases h : D.node i with
        | const c => simp [h,Gate.forget] at hi
        | lit k b => cases k <;> simp [h,Gate.forget] at hi
        | branch op k => simpa [h,Gate.forget] using hi
      exact projected_live_det D hd det uniq live orig x
        ⟨D.project.mask_sem_le _ x _ hx.1,D.project.mask_sem_le _ x _ hx.2⟩
    · simp [DAG.mask,live] at hi
  · intro x
    rw [← D.mask_project D.Live]
    apply ((D.mask D.Live).project_sem (D.mask_decomp hd _) D.root x).trans
    exact exists_congr fun y => ⟨D.mask_sem_le _ _ _,D.live_sem D.root _ (.here _)⟩

end Paper7.DNNF.OrdinaryScan

namespace Paper7.DNNF.OrdinaryTree.Tree
open DefinitionalCNF OrdinaryScan
variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The deterministic projection of the actual full CNF uses a computed
Boolean mask even when an unused declared witness would spoil uniqueness. -/
theorem cnf_pruned (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (cover : t.primal F)
    (uniq : ∀ (x : V → Bool) (y z : W → Bool), Holds F (Sum.elim x y) →
      Holds F (Sum.elim x z) → y = z) :
    ∃ (g : ℕ) (D : DAG (V ⊕ W) g), g ≤ t.size * (w+3) * 2^w * 5 ∧
      (mark D).updates = g + g^2 ∧ (projected D).Decomp ∧ (projected D).Deterministic ∧
      (∀ z, D.sem z D.root ↔ Holds F z) ∧
      ∀ x, (projected D).sem x (projected D).root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  obtain ⟨g,D,size,hd,det,h⟩ := t.cnf_relation F w conn width cover
  have uniqueD : UniqueWitness D := fun x y z hy hz => uniq x y z ((h _).mp hy) ((h _).mp hz)
  obtain ⟨pd,pdet,sem⟩ := projected_correct D hd det uniqueD
  exact ⟨g,D,size,mark_updates D,pd,pdet,h,fun x =>
    (sem x).trans (exists_congr fun y => h (Sum.elim x y))⟩

end Paper7.DNNF.OrdinaryTree.Tree

#print axioms Paper7.DNNF.OrdinaryScan.mark_updates
#print axioms Paper7.DNNF.OrdinaryScan.mark_correct
#print axioms Paper7.DNNF.OrdinaryScan.projected_correct
#print axioms Paper7.DNNF.OrdinaryTree.Tree.cnf_pruned
