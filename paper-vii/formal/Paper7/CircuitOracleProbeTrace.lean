import Paper7.CircuitOracleRational
import Paper7.CircuitOracleEnumeration

/-! Fully expand an ordinary clocked machine's *actual* query plan
into an adaptive raw-probe tree, and retain its concrete queried
addresses. Changing any unseen raw location preserves its result. -/

namespace Paper7.CircuitLanguages.Relativized.Probes
open Hidden ReductionCalls

def trace (table : A→Bool) : Tree A O→List A
  | .done _ => []
  | .call a next => a::trace table (next (table a))

theorem trace_length (p : Tree A O) (table : A→Bool) : (trace table p).length=Tree.reads table p := by
  induction p with
  | done => rfl
  | call a k ih => simp [trace,Tree.reads,ih]

theorem trace_same (p : Tree A O) (f g : A→Bool) (ok : ∀a∈trace f p,f a=g a) :
    Tree.value f p=Tree.value g p := by
  induction p with
  | done => rfl
  | call a k ih =>
    have head := ok a (List.mem_cons_self)
    have tail := ih (f a) (fun j hit => ok _ (List.mem_cons_of_mem a hit))
    simpa only [Tree.value,head] using tail

theorem trace_all (p : Tree A O) (ok : A→Prop) (all : TreeSub.All ok p) (f : A→Bool) :
    ∀a∈trace f p,ok a := by
  induction p with
  | done => simp [trace]
  | call a k ih =>
    intro x hit
    rcases List.mem_cons.mp hit with rfl|past
    · exact all.1
    · exact ih _ (all.2 _) _ past

theorem clock_tree (M : Machine q k) (C : WordSimulation.MultiTape.Config q k 2) (elapsed t : ℕ) :
    Depth.bound (Tree.ofPlan (M.plan elapsed C t))≤t ∧
    TreeSub.All (fun v : Word => v.length≤elapsed+t) (Tree.ofPlan (M.plan elapsed C t)) := by
  induction t generalizing elapsed C with
  | zero => exact ⟨le_rfl,trivial⟩
  | succ t ih =>
    have time : elapsed+1+t=elapsed+(t+1) := by omega
    rw [Machine.plan]
    split
    · exact ⟨Nat.zero_le _,trivial⟩
    · next a _ =>
      obtain ⟨depth,support⟩ := ih (WordSimulation.MultiTape.applyAction a C) (elapsed+1)
      exact ⟨depth.trans (Nat.le_succ _),time ▸ support⟩
    · next a b _ =>
      let next (v : Bool) := Tree.ofPlan (M.plan (elapsed+1) (WordSimulation.MultiTape.applyAction (if v then b else a) C) t)
      have small (v : Bool) := ih (WordSimulation.MultiTape.applyAction (if v then b else a) C) (elapsed+1)
      exact ⟨Nat.succ_le_succ (max_le (small false).1 (small true).1),
        (M.scan_length C 0 elapsed).trans (by omega),fun v => time ▸ (small v).2⟩

def execution (P : Scheme) (M : Machine q k) (x : ReductionLanguages.Input) (T : ℕ) :=
  TreeSub.replace (Tree.ofPlan (M.plan 0 (M.initial x) T)) P.expand

theorem execution_value (P : Scheme) (M : Machine q k) (x : ReductionLanguages.Input) (T : ℕ) (r : Raw→Bool) :
    Tree.value r (execution P M x T)=M.readout (M.execute (P.oracle r) 0 (M.initial x) T) := by
  rw [execution,TreeSub.value]
  exact (Tree.ofPlan_exact ..).1.trans (M.plan_exact _ _ _ _).1

theorem execution_bound (a : Exponent) (M : Machine q k) (x : ReductionLanguages.Input) (T : ℕ) :
    (Depth.bound (execution (CircuitScheme.scheme a.ticks) M x T):ℝ)≤
      (T:ℝ)*(2:ℝ)^potential a.beta (logSize T) := by
  let P := CircuitScheme.scheme a.ticks
  let p := Tree.ofPlan (M.plan 0 (M.initial x) T)
  have ⟨depth,original⟩ := clock_tree M (M.initial x) 0 T
  simp only [Nat.zero_add] at original
  have supports : TreeSub.All (fun z => (Depth.bound (P.expand z):ℝ)≤(2:ℝ)^potential a.beta (logSize T)) p := by
    apply all_mono _ _ _ original
    intro z fit
    exact (a.probes z).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pot_mono a.signs.2.2 (log_pos _) (log_mono fit)))
  exact (real_cost _ _ _ (by positivity) supports).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast depth) (by positivity))

theorem execution_support (P : Scheme) (M : Machine q k) (x : ReductionLanguages.Input) (T : ℕ) :
    TreeSub.All (fun v : Raw => (raw v.1 v.2).length≤T) (execution P M x T) := by
  have support := (clock_tree M (M.initial x) 0 T).2
  simp only [Nat.zero_add] at support
  generalize e : Tree.ofPlan (M.plan 0 (M.initial x) T)=p at support ⊢
  change TreeSub.All _ (TreeSub.replace (Tree.ofPlan (M.plan 0 (M.initial x) T)) P.expand)
  rw [e]
  clear e
  induction p with
  | done => trivial
  | call a k ih =>
    apply TreeSub.bind_all _ _ _ (P.raw_support T a support.1)
    intro b
    exact ih b (support.2 b)

end Paper7.CircuitLanguages.Relativized.Probes
#print axioms Paper7.CircuitLanguages.Relativized.Probes.execution_bound
#print axioms Paper7.CircuitLanguages.Relativized.Probes.execution_support
