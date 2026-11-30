import CP131.N12Guarded

/-! Executable regression cases for §1 N12. -/

namespace CP131.N12.Tests

open Paper7 Paper7.FinitePrecision Paper7.CorrelatedDegree Paper7.PromisePrecision
open TruncatedProbeMenu

abbrev Entry := Input Unit
abbrev FirstBank := Ports Entry (fun _ : Fin 1 => 3)
abbrev ParityRegs := Single FirstBank 1
abbrev InverseRegs := Single ParityRegs 3
abbrev OneRegs := Single InverseRegs 3
abbrev NumRegs := Single OneRegs 3

/-- At width three, subtract one from the inverse of the odd first quotient.
Halve that numerator locally in the second phase. -/
def second : Prog 1 NumRegs [1] 2 :=
  .phase (fun _ : Fin 1 => 2) (fun _ => ⟨1, by decide, .fresh ()⟩) (.ret (.fresh 0))

def oddHalf : Prog 1 ParityRegs [1] 2 :=
  .bind (.inverse (w := 3) (.old (.fresh 0))) <|
  .bind (.literal 3 1) <|
  .bind (.sub (w := 3) (.old (.fresh ())) (.fresh ())) second

/-- On the even branch take x/2. Its parity controls the local inverse and
second local quotient. All operations retain the originally declared widths. -/
def alternating : Prog 1 Entry [1, 1] 2 :=
  .dispatch (h := 1) (by decide) () (fun parity => if parity = 0 then
    .phase (fun _ : Fin 1 => 3) (fun _ => ⟨1, by decide, ()⟩) <|
      .bind (.project (w := 3) (h := 1) (by decide) (.fresh 0)) <|
        .dispatch (h := 1) (by decide) (.fresh ()) (fun halfParity =>
          if halfParity = 0 then .ret (.old (.old ())) else oddHalf)
    else .ret ())

def raw16 (_ : Unit) (s : Fin 16) : ℤ := s.val

def expected (s : Fin 16) : Word 2 :=
  if s.val % 2 = 1 then (s.val : Word 2) else
    if s.val % 4 = 0 then 0 else ((s.val / 4 : ℕ) : Word 2)

theorem alternating_all : ∀ s, alternating.run (inputs raw16 s) = some (expected s) := by decide

theorem alternating_certificate : Controlled raw16 1 [1, 1] 2 expected :=
  certified_run (L := [1, 1]) alternating expected alternating_all

/-- Two inputs follow exactly the same observed branch values (0,1), and the
wide payload still varies. -/
theorem wide_output_varies :
    alternating.run (inputs raw16 2) = some 0 ∧
    alternating.run (inputs raw16 6) = some 1 := by decide

/-- Actual legality is genuinely local for all three expensive operations. -/
theorem failed_outside :
    ¬ (2 ∣ ((1 : Word 4)).val) ∧
    ¬ ((0 : Word 3) * wordInverse (0 : Word 3) = 1) ∧
    ¬ (2 ∣ ((wordInverse (0 : Word 3) - 1)).val) := by decide

def poison : Prog 1 (Single Entry 1) [1] 1 :=
  .bind (.literal 2 1) <|
  .phase (fun _ : Fin 1 => 1) (fun _ => ⟨1, by decide, .fresh ()⟩) (.ret (.fresh 0))

/-- Both labels exist at width one. A constant dispatch makes the `1` label
unreachable. Its actual subprogram attempts an illegal quotient of one by two. -/
def dead : Prog 1 Entry [1] 1 :=
  .bind (.literal 1 0) <|
  .dispatch (h := 1) (by decide) (.fresh ()) (fun z => if z = 0 then .ret (.old ()) else poison)

theorem dead_branch_all : ∀ s, dead.run (inputs raw16 s) = some (s.val : Word 1) := by decide

theorem forced_dead_branch_rejects : ∀ s, poison.run
    (extendEnv (inputs raw16 s) (fun _ : Unit => (0 : Word 1))) = none := by decide

theorem dead_certificate : Controlled raw16 1 [1] 1 (fun s => (s.val : Word 1)) :=
  certified_run (L := [1]) dead _ dead_branch_all

/-- The even branch takes two differently sized numerators in parallel, with
exponents two and one. The odd branch takes an exponent-zero quotient. -/
def variableBank : Prog 1 Entry [2] 2 :=
  .dispatch (h := 1) (by decide) () (fun parity => if parity = 0 then
    .phase (fun _ : Fin 2 => 2)
      (fun j => if j = 0 then ⟨2, by decide, ()⟩ else ⟨1, by decide, ()⟩) <|
      .bind (.add (w := 2) (.fresh 0) (.fresh 1)) (.ret (.fresh ()))
    else .phase (fun _ : Fin 1 => 2) (fun _ => ⟨0, by decide, ()⟩) (.ret (.fresh 0)))

def rawBank (_ : Unit) (s : Fin 4) : ℤ := (4 * (s.val / 2) + s.val % 2 : ℕ)

def bankResult (s : Fin 4) : Word 2 := if s = 2 then 3 else (s.val % 2 : ℕ)

theorem variable_bank_all : ∀ s, variableBank.run (inputs rawBank s) = some (bankResult s) := by decide

theorem bank_single_cap : Controlled rawBank 1 [2] 2 bankResult :=
  certified_run (L := [2]) variableBank _ variable_bank_all

def rawEven (_ : Unit) (s : Bool) : ℤ := if s then 2 else 0

/-- In the same bank, x/2 gives the later low bit and x/4 is not exact on x=2.
Reading the bit after the bank cannot authorize the earlier x/4 on just x=0. -/
def premature : Prog 1 Entry [2] 1 :=
  .phase (fun _ : Fin 2 => 1)
    (fun j => if j = 0 then ⟨1, by decide, ()⟩ else ⟨2, by decide, ()⟩) <|
    .dispatch (h := 1) (by decide) (.fresh 0) (fun bit => if bit = 0 then .ret (.fresh 1) else
      .bind (.literal 1 0) (.ret (.fresh ())))

theorem future_does_not_authorize :
    premature.run (inputs rawEven false) = some 0 ∧
    premature.run (inputs rawEven true) = none ∧
    ¬ premature.Safe (inputs rawEven true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hs
  have e := (premature.run_spec (inputs rawEven true) _).mpr ⟨hs, rfl⟩
  have r : premature.run (inputs rawEven true) = none := by decide
  rw [r] at e
  contradiction

/-- The late bit really distinguishes these inputs. Before the phase every
legal one-bit observation agrees, even after any finite ordinary prefix. -/
def afterHalving : Prog 1 Entry [1] 1 :=
  .phase (fun _ : Fin 1 => 1) (fun _ => ⟨1, by decide, ()⟩) (.ret (.fresh 0))

theorem late_bit_distinguishes :
    afterHalving.run (inputs rawEven false) = some 0 ∧
    afterHalving.run (inputs rawEven true) = some 1 := by decide

theorem earlier_read_cannot_distinguish (pg : Prog 1 Entry [] 1)
    (safe : ∀ s, pg.Safe (inputs rawEven s)) :
    pg.eval (inputs rawEven false) = pg.eval (inputs rawEven true) := by
  have cert := certified (raw := rawEven) (L := []) pg safe
  have cells := controlled_cells cert 1 (k := 1) le_rfl (by decide)
  simp only [stageRaw, narrow_self] at cells
  obtain ⟨b, hb⟩ := cells.fixed le_rfl (fun _ => 0)
  have common (s : Bool) (i : Unit) : reduce 1 ((rawEven i s : ℤ) : Base) = 0 := by
    rw [map_intCast]
    cases i
    cases s <;> decide
  exact (hb false (common false)).trans (hb true (common true)).symm

#print axioms alternating_all
#print axioms alternating_certificate
#print axioms wide_output_varies
#print axioms failed_outside
#print axioms dead_branch_all
#print axioms forced_dead_branch_rejects
#print axioms dead_certificate
#print axioms variable_bank_all
#print axioms bank_single_cap
#print axioms future_does_not_authorize
#print axioms late_bit_distinguishes
#print axioms earlier_read_cannot_distinguish

end CP131.N12.Tests
