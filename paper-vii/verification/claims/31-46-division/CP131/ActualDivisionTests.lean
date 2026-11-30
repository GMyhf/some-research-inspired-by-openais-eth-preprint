import CP131.ActualDivisionPhysical

namespace CP131.ActualDivision.Tests
open Paper7 Paper7.FinitePrecision MvPolynomial

abbrev Inputs := Names Unit

def roomy : DAG Unit Inputs [100] 2 :=
  .bind (.const 3 (fun _ => 2)) <|
  .phase (fun _ : Fin 1 => 2) (fun _ => ⟨1, by decide, .new ()⟩) (.ret (.new 0))

def env : Registers Inputs := fun _ _ => 0

theorem unused_cap : roomy.actualCaps = [1] ∧ roomy.ledgerCaps = [1] ∧
    (roomy.trace () env).map Event.exponent = [1] ∧
    (roomy.run () env).map (fun r => (r.1, r.2.map Event.exponent)) = some (1, [1]) := by decide

/-- The paid maximum excludes a real event at width zero. Its actual operand
is retained in the unmodified ledger and the subsequent stage count is exact. -/
def zeroWidth : DAG Unit Inputs [9, 5] 1 :=
  .bind (.const 9 (fun _ => 0)) <|
  .phase (fun _ : Fin 1 => 0) (fun _ => ⟨9, by decide, .new ()⟩) <|
  .bind (.const 2 (fun _ => 2)) <|
  .phase (fun _ : Fin 1 => 1) (fun _ => ⟨1, by decide, .new ()⟩) (.ret (.new 0))

theorem discard_only_trivial_output : zeroWidth.actualCaps = [1, 0] ∧ zeroWidth.ledgerCaps = [1, 9] ∧
    (zeroWidth.trace () env).map Event.exponent = [9, 1] ∧
    (zeroWidth.trace () env).map Event.width = [0, 1] := by decide

theorem zero_output_recertified : Staged (fun _ : Unit => 4) [1, 0] 1
    (fun s => zeroWidth.eval () (readBox s)) := by
  have safe (s : Box (fun _ : Unit => 4)) : zeroWidth.Safe () (readBox s) := by
    simp [zeroWidth, DAG.Safe, Ordinary.Legal, Ordinary.eval, Division.event, Event.Legal, insert]
    decide
  exact zeroWidth.recertify () safe

/-- A discarded or missing receiver column cannot create a spurious witness. -/
def emptyReceiver : Receiver Unit Empty where
  h := 1
  side := fun _ => 1
  message := fun _ _ => 0
  p := 1
  positive := by decide
  schedule := [99]
  code := .phase (fun _ : Fin 1 => 1) (fun _ => ⟨99, by decide, 0⟩) (.ret (.new 0))
  safe := fun y => nomatch y

theorem empty_has_no_peak : emptyReceiver.caps = [0] := by simp [Receiver.caps, emptyReceiver]

private theorem unstaged {I : Type} {side : I → ℕ} {L w f} (g : Staged side L w f)
    (empty : L = []) : WordGate side w f := by
  induction g with
  | input _ w i => exact .input w i
  | constant _ w z => exact .constant w z
  | add _ _ l r => exact (l empty).add (r empty)
  | sub _ _ l r => exact (l empty).sub (r empty)
  | mul _ _ l r => exact (l empty).mul (r empty)
  | reciprocal _ legal ih => exact (ih empty).reciprocal legal
  | project hw _ ih => exact (ih empty).project hw
  | carry => cases empty
  | divide => cases empty

/-- If an adaptive extension is allowed a free two-bit sender observation,
it can return the high digit as a one-bit answer with no division whatsoever.
Its zero-cap execution cannot be recertified in frozen full-box `Staged`. -/
def freeRead (s : Box (fun _ : Unit => 4)) : Word 1 :=
  if ((s ()).val : Word 2) = 2 then 1 else 0

theorem free_sender_read_not_recertifiable : ¬ Staged (fun _ : Unit => 4) [] 1 freeRead := by
  intro prog
  obtain ⟨P, same⟩ := wordGate_representation (unstaged prog rfl)
  let x : Box (fun _ : Unit => 4) := fun _ => 0
  let z : Box (fun _ : Unit => 4) := fun _ => 2
  let red := Int.castRingHom (Word 1)
  have agree : evaluateWord 1 P x = evaluateWord 1 P z := by
    change red (eval₂Hom (RingHom.id ℤ) (fun _ : Unit => (0 : ℤ)) P) =
      red (eval₂Hom (RingHom.id ℤ) (fun _ : Unit => (2 : ℤ)) P)
    rw [map_eval₂Hom, map_eval₂Hom]
    have pair : (fun _ : Unit => red 0) = (fun _ => red 2) := by funext; decide
    rw [pair]
  rw [same] at agree
  exact (by decide : freeRead x ≠ freeRead z) agree

#print axioms unused_cap
#print axioms discard_only_trivial_output
#print axioms zero_output_recertified
#print axioms empty_has_no_peak
#print axioms free_sender_read_not_recertifiable

end CP131.ActualDivision.Tests
