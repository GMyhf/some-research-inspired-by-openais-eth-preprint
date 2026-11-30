import Paper7.ReductionAdaptiveCalls
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Insert

/-! A bounded deterministic raw-query trace with a shared cache. One
step is one available raw-probe slot. Previously answered queries
are replayed from the same cache, even across different input rows. -/

namespace Paper7.CircuitLanguages.Hidden
variable {A S O : Type} [DecidableEq A]

structure Routine (A S O : Type) where
  query : S→Option A
  resume : S→Bool→S
  output : S→O

structure Frame (A S : Type) where
  state : S
  seen : Finset A
  saved : A→Bool

namespace Routine
variable (R : Routine A S O)

def fresh (f : Frame A S) : Option A := (R.query f.state).filter (fun a => decide (a∉f.seen))

def advance (f : Frame A S) (reply : A→Bool) : Frame A S :=
  match R.query f.state with
  | none => ⟨R.resume f.state false,f.seen,f.saved⟩
  | some a =>
    if a∈f.seen then ⟨R.resume f.state (f.saved a),f.seen,f.saved⟩
    else ⟨R.resume f.state (reply a),insert a f.seen,Function.update f.saved a (reply a)⟩

def replay (s : S) (feed : ℕ→A→Bool) : ℕ→Frame A S
  | 0 => ⟨s,∅,fun _ => false⟩
  | i+1 => R.advance (replay s feed i) (feed i)

def raw (s : S) (table : A→Bool) : ℕ→S
  | 0 => s
  | i+1 => let v := raw s table i; R.resume v ((R.query v).any table)

theorem replay_actual (s : S) (table : A→Bool) (i : ℕ) :
    (R.replay s (fun _ => table) i).state=R.raw s table i ∧
    ∀a∈(R.replay s (fun _ => table) i).seen,(R.replay s (fun _ => table) i).saved a=table a := by
  induction i with
  | zero => simp [replay,raw]
  | succ i ih =>
    rw [replay,raw,←ih.1]
    unfold advance
    cases q : R.query (R.replay s (fun _ => table) i).state with
    | none => exact ⟨rfl,ih.2⟩
    | some a =>
      by_cases h : a∈(R.replay s (fun _ => table) i).seen
      · simp [h,ih.2 a h]
        exact ih.2
      · dsimp only
        rw [if_neg h]
        refine ⟨rfl,fun j mem => ?_⟩
        rcases Finset.mem_insert.mp mem with rfl|old
        · simp
        · have diff : j≠a := fun eq => h (eq ▸ old)
          simpa [diff] using ih.2 j old

def site (s : S) (feed : ℕ→A→Bool) (i : ℕ) := R.fresh (R.replay s feed i)

def positive (s : S) (feed : ℕ→A→Bool) (i : ℕ) := (R.site s feed i).any (feed i)

theorem advance_congr (f : Frame A S) (g h : A→Bool)
    (same : ∀a,R.fresh f=some a→g a=h a) : R.advance f g=R.advance f h := by
  cases q : R.query f.state with
  | none => simp [advance,q]
  | some a =>
    by_cases seen : a∈f.seen
    · simp [advance,q,seen]
    · have hit : R.fresh f=some a := by simp [fresh,q,seen]
      simp [advance,q,seen,same a hit]

theorem replay_positions (s : S) (feed : ℕ→A→Bool) (forced : ℕ→Bool) (t : ℕ)
    (same : ∀i,i<t→forced i=R.positive s feed i) :
    R.replay s (fun i _ => forced i) t=R.replay s feed t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [replay,replay,ih (fun i lt => same i (by omega))]
    apply R.advance_congr
    intro a hit
    have atStep := same t (Nat.lt_succ_self _)
    simpa only [positive,site,hit,Option.any_some] using atStep

theorem seen_succ (s : S) (feed : ℕ→A→Bool) (i : ℕ) :
    (R.replay s feed i).seen⊆(R.replay s feed (i+1)).seen := by
  rw [replay]
  unfold advance
  split
  · rfl
  · split
    · rfl
    · exact Finset.subset_insert ..

theorem after_fresh (s : S) (feed : ℕ→A→Bool) (i : ℕ) (a : A) (hit : R.site s feed i=some a) :
    a∈(R.replay s feed (i+1)).seen := by
  have q : R.query (R.replay s feed i).state=some a ∧ a∉(R.replay s feed i).seen := by
    simpa [site,fresh,Option.filter_eq_some_iff] using hit
  rw [replay,advance,q.1]
  simp [q.2]

theorem fresh_unique (s : S) (feed : ℕ→A→Bool) {i j : ℕ} (before : i<j)
    (a : A) (left : R.site s feed i=some a) (right : R.site s feed j=some a) : False := by
  have mono : Monotone (fun k => (R.replay s feed k).seen) := monotone_nat_of_le_succ (R.seen_succ s feed)
  have already := mono before (R.after_fresh s feed i a left)
  have q : R.query (R.replay s feed j).state=some a ∧ a∉(R.replay s feed j).seen := by
    simpa [site,fresh,Option.filter_eq_some_iff] using right
  exact q.2 already

end Routine
end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.Routine.replay_positions
#print axioms Paper7.CircuitLanguages.Hidden.Routine.fresh_unique
