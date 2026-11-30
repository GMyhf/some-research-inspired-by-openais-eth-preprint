import Paper7.GlobalWeightedOriginal

/-! Totality only on genuine witness tables suffices. An arbitrary state
machine may loop on impossible answer histories. Finite-cube totality
provides a common cutoff, and unrolling preserves every genuine completed
run, including its exact list of actual queries.
-/
namespace Paper7.GlobalWeighted
open scoped Classical
open NormalBarrier.Adaptive

variable {I S : Type*}

inductive Action (I S : Type*) where
  | halt (b : Bool)
  | ask (q : Query I) (next : (ℕ → Bool) → S)

def execute (step : S → Action I S) (x : I → Bool) : ℕ → S → Option (Bool × List (Query I))
  | 0, _ => none
  | n+1, s => match step s with
    | .halt b => some (b, [])
    | .ask q next => (execute step x n (next (q.read x))).map (fun r => (r.1, q::r.2))

def unroll (step : S → Action I S) : ℕ → S → Algorithm (Query I) (ℕ → Bool)
  | 0, _ => .halt false
  | n+1, s => match step s with
    | .halt b => .halt b
    | .ask q next => .ask q (fun r => unroll step n (next r))

theorem execute_stable (step : S → Action I S) (x : I → Bool) (n : ℕ) (s : S)
    (r : Bool × List (Query I)) (h : execute step x n s = some r) (k : ℕ) :
    execute step x (n+k) s = some r := by
  induction n generalizing s r with
  | zero => simp [execute] at h
  | succ n ih =>
    rw [show n+1+k = (n+k)+1 by omega]
    cases hs : step s with
    | halt b => simpa [execute, hs] using h
    | ask q next =>
      simp only [execute, hs] at h
      obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
      have keep := ih _ _ hv
      simp [execute, hs, keep, he]

theorem execute_unique (step : S → Action I S) (x : I → Bool) (s : S) (n m : ℕ)
    (r v : Bool × List (Query I)) (hr : execute step x n s = some r)
    (hv : execute step x m s = some v) : r = v := by
  have a := execute_stable step x n s r hr m
  have b := execute_stable step x m s v hv n
  rw [Nat.add_comm m n] at b
  exact Option.some.inj (a.symm.trans b)

theorem unroll_completed (step : S → Action I S) (x : I → Bool) (n : ℕ) (s : S)
    (b : Bool) (qs : List (Query I)) (h : execute step x n s = some (b,qs)) :
    evaluate Query.read x (unroll step n s) = b ∧ path Query.read x (unroll step n s) = qs := by
  induction n generalizing s qs with
  | zero => simp [execute] at h
  | succ n ih =>
    cases hs : step s with
    | halt r =>
      simp only [execute, hs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp [unroll, hs, evaluate, path]
    | ask q next =>
      simp only [execute, hs] at h
      obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
      have bval : v.1 = b := congrArg Prod.fst he
      have trace : q::v.2 = qs := congrArg Prod.snd he
      have sub := ih (next (q.read x)) v.2 (by simpa only [← bval] using hv)
      simp [unroll, hs, evaluate, path, sub.1, sub.2, trace]

variable [Fintype I] [DecidableEq I]

theorem uniform_unroll (step : S → Action I S) (s : S) (answer : (I → Bool) → Bool)
    (total : ∀ x, ∃ n qs, execute step x n s = some (answer x,qs)) :
    ∃ N, ∀ x, ∃ qs, execute step x N s = some (answer x,qs) := by
  let time (x : I → Bool) := (total x).choose
  let N := Finset.univ.sup time
  refine ⟨N,fun x => ?_⟩
  obtain ⟨qs,hqs⟩ := (total x).choose_spec
  have bound : time x ≤ N := Finset.le_sup (Finset.mem_univ x)
  refine ⟨qs, ?_⟩
  have stable := execute_stable step x (time x) s (answer x,qs) hqs (N-time x)
  simpa only [Nat.add_sub_of_le bound] using stable

/-- The original lower bound for every completed zero run of an arbitrary
deterministic machine, with no assumption on impossible histories. -/
theorem actual_machine_zero_path (step : S → Action I S) (s : S)
    (answer : (I → Bool) → Bool) (correct : ∀ x, answer x = false ↔ x = zeroTable)
    (total : ∀ x, ∃ n qs, execute step x n s = some (answer x,qs))
    (n : ℕ) (qs : List (Query I)) (zero : execute step zeroTable n s = some (false,qs)) :
    Fintype.card I ≤ (qs.map (fun q => ∑ j ∈ q.positions, q.price j)).sum := by
  obtain ⟨N,done⟩ := uniform_unroll step s answer total
  have values (x : I → Bool) : evaluate Query.read x (unroll step N s) = answer x := by
    obtain ⟨trace,htrace⟩ := done x
    exact (unroll_completed step x N s _ _ htrace).1
  have bound := actual_zero_path (unroll step N s) (fun x => by rw [values]; exact correct x)
  obtain ⟨trace,htrace⟩ := done zeroTable
  have equal := execute_unique step zeroTable s N n _ _ htrace zero
  have sameTrace : trace = qs := congrArg Prod.snd equal
  rw [(unroll_completed step zeroTable N s _ _ htrace).2, sameTrace] at bound
  exact bound

#print axioms uniform_unroll
#print axioms actual_machine_zero_path
end Paper7.GlobalWeighted
