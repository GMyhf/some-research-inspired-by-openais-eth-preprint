import Paper7.CircuitOracleCountScheme

/-! Charge expansions only at actual nodes of the source query tree.
The full polynomial/length factor applies on both response branches. -/

namespace Paper7.CircuitLanguages.Relativized.Probes
open Hidden

theorem restrict_depth (p : Tree Word O) (n : ℕ) : Depth.bound (Payload.restrict n p)≤Depth.bound p := by
  induction p with
  | done => rfl
  | call a k ih =>
    rw [Payload.restrict]
    split
    · exact Nat.succ_le_succ (max_le_max (ih false) (ih true))
    · exact (ih false).trans ((Depth.side k false).trans (Nat.le_succ _))

theorem restrict_all (p : Tree Word O) (n : ℕ) (ok : Word→Prop) (hp : TreeSub.All ok p) :
    TreeSub.All (fun a => ok a.val) (Payload.restrict n p) := by
  induction p with
  | done => trivial
  | call a k ih =>
    rw [Payload.restrict]
    split
    · exact ⟨hp.1,fun b => ih b (hp.2 b)⟩
    · exact ih false (hp.2 false)

theorem multiply_on (p : Tree A O) (look : A→Tree B Bool) (m : ℕ)
    (small : TreeSub.All (fun a => Depth.bound (look a)≤m) p) :
    Depth.bound (TreeSub.replace p look)≤Depth.bound p*m := by
  induction p with
  | done => simp [TreeSub.replace,Depth.bound]
  | call a k ih =>
    change Depth.bound ((look a).bind _)≤(max _ _+1)*m
    rw [Nat.succ_mul,Nat.add_comm]
    exact (Depth.bind _ _ _ (fun b => (ih b (small.2 b)).trans (Nat.mul_le_mul_right m (Depth.side k b)))).trans
      (Nat.add_le_add_right small.1 _)

theorem all_mono (p : Tree A O) (ok next : A→Prop) (source : TreeSub.All ok p) (grow : ∀a,ok a→ next a) :
    TreeSub.All next p := by
  induction p with
  | done => trivial
  | call a k ih => exact ⟨grow _ source.1,fun b => ih b (source.2 b)⟩

theorem real_cost (p : Tree A O) (look : A→Tree B Bool) (M : ℝ) (positive : 0≤M)
    (small : TreeSub.All (fun a => (Depth.bound (look a):ℝ)≤M) p) :
    (Depth.bound (TreeSub.replace p look):ℝ)≤(Depth.bound p:ℝ)*M := by
  have integral := all_mono p _ _ small (fun a h => (Nat.le_floor_iff positive).mpr h)
  have whole := multiply_on p look ⌊M⌋₊ integral
  have left : (Depth.bound (TreeSub.replace p look):ℝ)≤(Depth.bound p:ℝ)*(⌊M⌋₊:ℝ) := by exact_mod_cast whole
  exact left.trans (mul_le_mul_of_nonneg_left (Nat.floor_le positive) (by positivity))

end Paper7.CircuitLanguages.Relativized.Probes
#print axioms Paper7.CircuitLanguages.Relativized.Probes.real_cost
