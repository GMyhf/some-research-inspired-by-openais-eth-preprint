import Paper7.RegionDemandGroundPlayed

/-! The calls made directly by one installed dialogue, along its actual
parent continuation. Their list retains the result of each child evaluation. -/
noncomputable section
namespace CP131.GroundDialogueTrace

open Paper7 Paper7.RegionHierarchy.Deployment Paper7.RegionHierarchy.Deployment.Demand
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.StackFile Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Frames

structure DirectCall where
  caller : Word
  child : Word
  savedParent : Word
  reply : Word

/-- The direct child belongs to the current invocation. Its evaluation has
output `arg`, and the parent resumes precisely with that output. -/
def immediate {L : Word → Event → Prop} {src out : Word}
    (ev : Evaluation L src out) : List DirectCall :=
  match ev with
  | .returned _ => []
  | .advanced _ tail => immediate tail
  | .descended (q := q) (child := c) (parent := p) (arg := arg) _ _ tail =>
    ⟨q, c, p, arg⟩ :: immediate tail

def DirectCall.row (call : DirectCall) (prior : List Word) : Response :=
  ⟨.descend call.child call.savedParent, call.caller, prior⟩

/-- On flattening the original tree, the projected rows occur in the
original order and retain their multiplicity and surrounding stack. -/
theorem rows_sublist {L : Word → Event → Prop} {src out : Word}
    (ev : Evaluation L src out) (prior : List Word) :
    List.Sublist ((immediate ev).map (fun c => c.row prior)) (ev.events prior) := by
  induction ev with
  | returned _ => exact List.nil_sublist _
  | advanced _ tail ih => exact List.Sublist.cons _ ih
  | @descended src child parent arg out first inside tail ihChild ihTail =>
    exact List.Sublist.cons₂ _ (ihTail.trans (List.sublist_append_right _ _))

/-- The complete child input contains the original source, vertex index,
and every ordered port bit. -/
def expected (region self : ℕ) (origin : Word) (a : Dialogue U)
    (value : Key U → Word) (j : ℕ) : DirectCall :=
  ⟨enter self (pair origin (a.cur j)), enter region (queryFile origin (a.op j).key),
    Frames.save self (pair origin (a.op j).value), value (a.op j).key⟩

/-- Strengthens the frozen `GroundFrames.played` under its original
premises. The call list is extracted from the very evaluation whose
bill and depth appear in the conclusion. -/
theorem played (R : Routine) (region self M W K S F d : ℕ) (origin : Word)
    (a : Dialogue U) (value : Key U → Word) (uses : a.Uses value)
    (act : ∀ j (_ : j < a.count), let m := Suspend.move origin a j
      Suspend.One R M W K (enter self (pair origin (a.cur j))) (GroundFrames.event region self m))
    (restore : ∀ j (_ : j + 1 < a.count), let m := Suspend.move origin a j
      let reply := value m.op.key
      Suspend.One R M W S (back self (pair origin m.op.value) reply)
        (.advance (enter self (pair origin (continued m.op.value reply)))))
    (child : ∀ j (_ : j + 1 < a.count), let m := Suspend.move origin a j
      Suspend.Run R M W F d (enter region m.request) (value m.op.key)) :
    ∃ ev : Evaluation (StackMeter.Legal R M W) (enter self (pair origin (began a.source))) a.reply,
      StackMeter.bill R W ev ≤ a.count * (K + S + F) ∧ ev.depth ≤ d + 1 ∧
      immediate ev = (List.range (a.count - 1)).map (expected region self origin a value) := by
  have rest (b j : ℕ) (remaining : j + b + 1 = a.count) :
      ∃ ev : Evaluation (StackMeter.Legal R M W) (enter self (pair origin (a.cur j))) a.reply,
        StackMeter.bill R W ev ≤ (b + 1) * (K + S + F) ∧ ev.depth ≤ d + 1 ∧
        immediate ev = (List.range' j b).map (expected region self origin a value) := by
    induction b generalizing j with
    | zero =>
      have last : j + 1 = a.count := by omega
      have live : j < a.count := by omega
      let m := Suspend.move origin a j
      have flag : m.op.finish = true := (a.status j live).trans (decide_eq_true last)
      have answer : m.op.value = a.reply := by
        change (a.op j).value = a.reply
        rw [show j = a.count - 1 by omega, a.last]
      have action := act j live
      change Suspend.One R M W K _ (GroundFrames.event region self m) at action
      rw [GroundFrames.event, if_pos flag, answer] at action
      refine ⟨.returned action.1, action.2.trans ?_, Nat.zero_le _, rfl⟩
      simp only [Nat.zero_add, Nat.one_mul]
      omega
    | succ b ih =>
      have more : j + 1 < a.count := by omega
      have live : j < a.count := by omega
      let m := Suspend.move origin a j
      have flag : m.op.finish = false :=
        (a.status j live).trans (decide_eq_false (by omega))
      have action := act j live
      change Suspend.One R M W K _ (GroundFrames.event region self m) at action
      rw [GroundFrames.event, if_neg (Bool.eq_false_iff.mp flag)] at action
      have backStep := restore j more
      obtain ⟨inside, childBill, childDepth⟩ := child j more
      have again := ih (j + 1) (by omega)
      rw [uses j more] at again
      obtain ⟨tail, tailBill, tailDepth, tailCalls⟩ := again
      let whole : Evaluation (StackMeter.Legal R M W) (enter self (pair origin (a.cur j))) a.reply :=
        .descended action.1 inside (.advanced backStep.1 tail)
      have billed := Nat.add_le_add (Nat.add_le_add action.2 childBill) (Nat.add_le_add backStep.2 tailBill)
      refine ⟨whole, billed.trans ?_, max_le (Nat.add_le_add_right childDepth 1) tailDepth, ?_⟩
      · rw [Nat.succ_mul (b + 1)]
        omega
      · change expected region self origin a value j :: immediate tail =
          (List.range' j (b + 1)).map _
        rw [List.range'_succ, List.map_cons, tailCalls]
  have first := rest (a.count - 1) 0 (by have := a.positive; omega)
  rw [a.first, Nat.sub_add_cancel a.positive] at first
  simpa only [List.range_eq_range'] using first

end CP131.GroundDialogueTrace

#print axioms CP131.GroundDialogueTrace.DirectCall
#print axioms CP131.GroundDialogueTrace.immediate
#print axioms CP131.GroundDialogueTrace.DirectCall.row
#print axioms CP131.GroundDialogueTrace.rows_sublist
#print axioms CP131.GroundDialogueTrace.expected
#print axioms CP131.GroundDialogueTrace.played
