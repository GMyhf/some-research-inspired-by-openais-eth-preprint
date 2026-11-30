import TrackGather
import ActualPascal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.T2ModeMachine
open Paper7 NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ActualTrack

private theorem rootExists (n : Nat) : ∃ j : Nat, n ≤ j^4 := by
  refine ⟨n, ?_⟩
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 4)
    simpa only [Nat.pow_one] using h

def groups (n : Nat) : Nat := Nat.find (rootExists n)

theorem groups_spec (n : Nat) : n ≤ (groups n)^4 :=
  Nat.find_spec (rootExists n)

theorem groups_le_input (n : Nat) : groups n ≤ n := by
  exact Nat.find_min' (rootExists n) (by
    cases n with
    | zero => decide
    | succ n =>
      have h := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 4)
      simpa only [Nat.pow_one] using h)

theorem below_groups_iff (n j : Nat) : j < groups n ↔ j^4 < n := by
  constructor
  · intro h
    by_contra! x
    exact (Nat.not_le_of_gt h) (Nat.find_min' (rootExists n) x)
  · intro h
    by_contra! x
    exact (Nat.not_le_of_gt h) ((groups_spec n).trans (Nat.pow_le_pow_left x 4))

def emits (n j : Nat) : List Bool := if j^4 < n then [true] else []

theorem emits_prints : Prints (fun a : Nat × Nat => pair (tally a.1) (tally a.2))
    (fun a => emits a.1 a.2) := by
  let src := fun a : Nat × Nat => pair (tally a.1) (tally a.2)
  let c := copy src
  let v := fun a : Nat × Nat => fun _ : Fin 1 => a.2
  have tick (i : Fin 1) : Prints src (fun a=>tally (v a i)) := c.second
  let sq : Term 1 := (Term.var 0).times (.var 0)
  have pow4 : Prints src (fun a=>tally (a.2^4)) := by
    apply (term src (by decide : 1 ≤ 252) v tick (sq.times sq)).congr
    intro a
    simp [sq,v,Term.times_value,Term.eval,pow_succ,Nat.mul_assoc]
  let rest := ActualPascal.diff c.first pow4
  apply (rest.ifEmpty (constant src []) (constant src [true])).congr
  intro a
  change (if (tally (a.1-a.2^4)).length=0 then [] else [true]) = emits a.1 a.2
  by_cases h : a.2^4 < a.1
  · simp [tally,emits,h,show a.1-a.2^4 ≠ 0 by omega]
  · simp [tally,emits,h,show a.1-a.2^4 = 0 by omega]

theorem gathered_exact (n k : Nat) : gathered emits n k = tally (min k (groups n)) := by
  induction k with
  | zero => simp [gathered,tally]
  | succ k ih =>
    have h : gathered emits n (k+1)=gathered emits n k ++ emits n k := by
      unfold gathered
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [h, ih]
    by_cases e : k < groups n
    · have b := (below_groups_iff n k).mp e
      simp only [emits,if_pos b,min_eq_left (Nat.le_of_lt e),min_eq_left (Nat.succ_le_iff.mpr e)]
      simp [tally,List.replicate_succ']
    · have b := fun z => e ((below_groups_iff n k).mpr z)
      rw [emits,if_neg b,min_eq_right (by omega : groups n ≤ k),
        min_eq_right (by omega : groups n ≤ k+1),List.append_nil]

/-- The actual tape computes the least J with n ≤ J^4, with no advice field.
The gather visits n+1 indices; every unary intermediate is polynomial. -/
theorem computes_groups : Computes tally (fun n => tally (groups n)) := by
  have step : Computes (fun a : Nat × Nat=>pair (tally a.1) (tally a.2))
      (fun a=>emits a.1 a.2) := emits_prints.computes
  have g := gather tally id emits step
  have frame : Prints tally (fun n => limitInput n (tally n)) := (copy tally).both (copy tally)
  apply (frame.computes.then_ g).congr
  intro n
  simp [gathered_exact,min_eq_right ((groups_le_input n).trans (Nat.le_succ _))]

theorem groups_zero : groups 0 = 0 := Nat.eq_zero_of_le_zero (groups_le_input 0)

theorem groups_pos {n : Nat} (h : 0<n) : 0<groups n := by
  by_contra! h'
  have q := groups_spec n
  rw [Nat.eq_zero_of_le_zero h'] at q
  simp at q
  omega

/-- On physical input pair(n, query), print the layout's literal pair(J, query). -/
theorem prepares_grouped_query :
    Computes (fun a : Nat × List Bool => pair (tally a.1) a.2)
      (fun a => pair (tally (groups a.1)) a.2) := by
  let src := fun a : Nat × List Bool => pair (tally a.1) a.2
  exact (((copy src).first.computes.then_ (computes_groups.reindex Prod.fst)).both (copy src).second.computes)

#print axioms groups_spec
#print axioms groups_le_input
#print axioms below_groups_iff
#print axioms emits_prints
#print axioms gathered_exact
#print axioms computes_groups
#print axioms groups_zero
#print axioms groups_pos
#print axioms prepares_grouped_query
end SharpETH.Compact.T2ModeMachine

