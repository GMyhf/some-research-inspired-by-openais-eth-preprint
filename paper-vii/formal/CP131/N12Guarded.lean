import Paper7.FinitePrecisionControlledMatrix
import Mathlib.Data.Nat.Totient

/-! Causal finite guarded programs for Paper VII, §1 N12.

`past` uses the frozen newest-first `Controlled` convention. Source programs
list the remaining caps in chronological order. A `phase` appends any finite
bank of parallel exact quotients. Its numerators refer only to earlier slots.
The continuation can inspect their outputs. An observation selects source
syntax, never a free sender-dependent payload. -/

namespace CP131.N12

open Paper7 Paper7.FinitePrecision Paper7.CorrelatedDegree
open TruncatedProbeMenu Paper7.NativeCauchy Paper7.PromisePrecision MvPolynomial

/-- Register names after adding a typed bank, with all previous names retained. -/
inductive Ports (Γ : ℕ → Type) {J : Type} (width : J → ℕ) : ℕ → Type where
  | old {w} (r : Γ w) : Ports Γ width w
  | fresh (j : J) : Ports Γ width (width j)

abbrev Single (Γ : ℕ → Type) (v : ℕ) := Ports Γ (fun _ : Unit => v)
abbrev Env (Γ : ℕ → Type) := ∀ w, Γ w → Word w

def extendEnv {Γ : ℕ → Type} {J : Type} {width : J → ℕ}
    (ρ : Env Γ) (values : ∀ j, Word (width j)) : Env (Ports Γ width)
  | _, .old r => ρ _ r
  | _, .fresh j => values j

/-- One ordinary typed register instruction. Observation and creation widths
are checked at construction. Receiver-local constants are fixed by the program. -/
inductive Op (Γ : ℕ → Type) (c : ℕ) : ℕ → Type where
  | literal (w : ℕ) (z : ℤ) : Op Γ c w
  | add {w} (r t : Γ w) : Op Γ c w
  | sub {w} (r t : Γ w) : Op Γ c w
  | mul {w} (r t : Γ w) : Op Γ c w
  | inverse {w} (r : Γ w) : Op Γ c w
  | project {w h} (hw : h ≤ w) (r : Γ w) : Op Γ c h
  | sectionWord {w h} (hw : h ≤ w) (hc : h ≤ c) (r : Γ h) : Op Γ c w

/-- Total computational candidate for a reciprocal. On every unit it is the
unique inverse, including the trivial width-zero ring. The checked interpreter
uses the product test before permitting an inverse instruction. -/
def wordInverse {w : ℕ} (x : Word w) : Word w := x ^ (2 ^ (w - 1) - 1 : ℕ)

theorem wordInverse_unique {w : ℕ} {x y : Word w} (legal : x * y = 1) : wordInverse x = y := by
  have card : Fintype.card (Word w)ˣ = 2 ^ (w - 1) := by
    rw [ZMod.card_units_eq_totient]
    cases w with
    | zero => simp
    | succ k => simp [Nat.totient_prime_pow_succ Nat.prime_two]
  simpa [wordInverse, card] using unit_reciprocal_power x y legal

theorem wordInverse_legal {w : ℕ} (x : Word w) : x * wordInverse x = 1 ↔ IsUnit x := by
  constructor
  · intro h
    exact ⟨Units.mkOfMulEqOne x (wordInverse x) h, rfl⟩
  · intro h
    have u := ZMod.mul_inv_of_unit x h
    rw [wordInverse_unique u]
    exact u

def Op.eval {Γ c w} (op : Op Γ c w) (ρ : Env Γ) : Word w :=
  match op with
  | .literal _ z => z
  | .add r t => ρ _ r + ρ _ t
  | .sub r t => ρ _ r - ρ _ t
  | .mul r t => ρ _ r * ρ _ t
  | .inverse r => wordInverse (ρ _ r)
  | .project hw r => narrow hw (ρ _ r)
  | .sectionWord _ _ r => ((ρ _ r).val : Word _)

def Op.Legal {Γ c w} (op : Op Γ c w) (ρ : Env Γ) : Prop :=
  match op with
  | .inverse r => ρ _ r * wordInverse (ρ _ r) = 1
  | _ => True

instance {Γ c w} (op : Op Γ c w) (ρ : Env Γ) : Decidable (op.Legal ρ) := by
  cases op <;> unfold Op.Legal <;> infer_instance

/-- The numerator has exactly the input width required for this public shift. -/
structure Quot (Γ : ℕ → Type) (cap w : ℕ) where
  exponent : ℕ
  fits : exponent ≤ cap
  numerator : Γ (exponent + w)

def Quot.eval {Γ a w} (d : Quot Γ a w) (ρ : Env Γ) : Word w :=
  publicShift w d.exponent (ρ _ d.numerator)

def Quot.Legal {Γ a w} (d : Quot Γ a w) (ρ : Env Γ) : Prop :=
  2 ^ d.exponent ∣ (ρ _ d.numerator).val

instance {Γ a w} (d : Quot Γ a w) (ρ : Env Γ) : Decidable (d.Legal ρ) :=
  inferInstanceAs (Decidable (2 ^ d.exponent ∣ (ρ _ d.numerator).val))

/-- A finite program with a public list of future caps. A `ret` may finish early.
The finite-word dispatch can branch on the current register file only. -/
inductive Prog (c : ℕ) : (ℕ → Type) → List ℕ → ℕ → Type 1 where
  | ret {Γ future w} (r : Γ w) : Prog c Γ future w
  | bind {Γ future v w} (op : Op Γ c v) (next : Prog c (Single Γ v) future w) :
      Prog c Γ future w
  | dispatch {Γ future h w} (hc : h ≤ c) (r : Γ h)
      (branches : Word h → Prog c Γ future w) : Prog c Γ future w
  | phase {Γ a future w} {n : ℕ} (width : Fin n → ℕ)
      (batch : ∀ j, Quot Γ a (width j)) (next : Prog c (Ports Γ width) future w) :
      Prog c Γ (a :: future) w

/-- Count all instruction nodes, including unexecuted alternatives and every
parallel quotient. Every dispatch table is bounded by its finite word type. -/
def Prog.nodes {c Γ future w} (p : Prog c Γ future w) : ℕ :=
  match p with
  | .ret _ => 1
  | .bind _ k => 1 + k.nodes
  | .dispatch _ _ k => 1 + ∑ b, (k b).nodes
  | .phase (n := n) _ _ k => 1 + n + k.nodes

/-- Value on an execution. Its definedness is checked separately below. -/
def Prog.eval {c Γ future w} (p : Prog c Γ future w) (ρ : Env Γ) : Word w :=
  match p with
  | .ret r => ρ _ r
  | .bind op k => k.eval (extendEnv ρ (fun _ : Unit => op.eval ρ))
  | .dispatch _ r k => (k (ρ _ r)).eval ρ
  | .phase _ batch k => k.eval (extendEnv ρ (fun j => (batch j).eval ρ))

/-- Only operations on the actual executed path must be defined. -/
def Prog.Safe {c Γ future w} (p : Prog c Γ future w) (ρ : Env Γ) : Prop :=
  match p with
  | .ret _ => True
  | .bind op k => op.Legal ρ ∧ k.Safe (extendEnv ρ (fun _ : Unit => op.eval ρ))
  | .dispatch _ r k => (k (ρ _ r)).Safe ρ
  | .phase _ batch k => (∀ j, (batch j).Legal ρ) ∧
      k.Safe (extendEnv ρ (fun j => (batch j).eval ρ))

/-- The executable interpreter stops on an illegal operation, including a single
illegal member of an executed bank. Inactive alternatives are never evaluated. -/
def Prog.run {c Γ future w} (p : Prog c Γ future w) (ρ : Env Γ) : Option (Word w) :=
  match p with
  | .ret r => some (ρ _ r)
  | .bind op k => if op.Legal ρ then k.run (extendEnv ρ (fun _ : Unit => op.eval ρ)) else none
  | .dispatch _ r k => (k (ρ _ r)).run ρ
  | .phase _ batch k => if ∀ j, (batch j).Legal ρ then
      k.run (extendEnv ρ (fun j => (batch j).eval ρ)) else none

theorem Prog.run_spec {c Γ future w} (p : Prog c Γ future w) (ρ : Env Γ) (y : Word w) :
    p.run ρ = some y ↔ p.Safe ρ ∧ p.eval ρ = y := by
  induction p with
  | ret r => simp [run, Safe, eval]
  | bind op k ih => by_cases h : op.Legal ρ <;> simp [run, Safe, eval, h, ih]
  | dispatch hc r k ih => exact ih (ρ _ r) ρ y
  | phase width batch k ih => by_cases h : ∀ j, (batch j).Legal ρ <;> simp [run, Safe, eval, h, ih]

/-- A branch's actual reachability computation. The observer is evaluated
only if the parent branch was reached. -/
def matchBranch {S : Type} {h : ℕ} (m : S → Bool) (f : S → Word h) (b : Word h) : S → Bool :=
  fun s => if m s then decide (f s = b) else false

/-- Replace values outside a reachable branch at their original width. -/
def maskValue {S : Type} {w : ℕ} (m : S → Bool) (f : S → Word w) (z : Word w) : S → Word w :=
  fun s => if m s then f s else z

variable {I S : Type} {raw : I → S → ℤ} {c : ℕ}

/-- The compiler constructs this witness from actual observations. Each test
was available before the branch it authorized. -/
inductive Visible (raw : I → S → ℤ) (c : ℕ) (past : List ℕ) : (S → Bool) → Prop where
  | root : Visible raw c past (fun _ => true)
  | step {m h} (older : Visible raw c past m) (hc : h ≤ c) (f : S → Word h)
      (observed : Controlled raw c past h (maskValue m f 0)) (b : Word h) :
      Visible raw c past (matchBranch m f b)

theorem Visible.keep {past m} (hm : Visible raw c past m) (a : ℕ) : Visible raw c (a :: past) m := by
  induction hm with
  | root => exact .root
  | step _ hc f known b ih => exact .step ih hc f (known.keep a) b

/-- Any reached-branch choice can be implemented at this stage using original
bounded selectors, even when the observation budget is zero. -/
theorem Visible.mux {past m} (hm : Visible raw c past m) {w} {x y : S → Word w}
    (hx : Controlled raw c past w x) (hy : Controlled raw c past w y) :
    Controlled raw c past w (fun s => if m s then x s else y s) := by
  induction hm generalizing x y with
  | root => simpa using hx
  | @step m h _ hc f known b ih =>
    have select : Controlled raw c past w
        (fun s => if maskValue m f 0 s = b then x s else y s) := by
      apply Controlled.select hc known (fun t s => if t = b then x s else y s)
      intro t
      by_cases ht : t = b <;> simp [ht, hx, hy]
    have glue := ih select hy
    convert glue using 1
    funext s
    by_cases hm : m s = true <;> simp [hm, matchBranch, maskValue]

/-- A bounded read from any earlier stage remains available at the final stage. -/
theorem carry {past w f} (cert : Controlled raw c past w f) (future : List ℕ) :
    Controlled raw c (future.reverse ++ past) w f := by
  induction future generalizing past with
  | nil => simpa using cert
  | cons a tail ih => simpa [List.reverse_cons, List.append_assoc] using ih (cert.keep a)

/-- Every current register has a global certificate for its zero-filled
extension. This is an internal invariant. Initial coordinates establish it. -/
def Known {Γ : ℕ → Type} (raw : I → S → ℤ) (c : ℕ) (past : List ℕ)
    (m : S → Bool) (ρ : S → Env Γ) : Prop :=
  ∀ w (r : Γ w), Controlled raw c past w (maskValue m (fun s => ρ s w r) 0)

theorem Known.branch {Γ past m ρ} (known : Known (Γ := Γ) raw c past m ρ)
    (hm : Visible raw c past m) {h} (hc : h ≤ c) (r : Γ h) (b : Word h) :
    Known raw c past (matchBranch m (fun s => ρ s h r) b) ρ := by
  let child := hm.step hc (fun s => ρ s h r) (known h r) b
  intro w t
  have zero : Controlled raw c past w (fun _ => (0 : Word w)) := by
    simpa using Controlled.constant (raw := raw) (c := c) past w 0
  have gated := child.mux (known w t) zero
  convert gated using 1
  funext s
  by_cases hs : m s = true <;> simp [maskValue, matchBranch, hs]

theorem Op.certify {Γ past m ρ w} (op : Op Γ c w) (hm : Visible raw c past m)
    (known : Known raw c past m ρ) (legal : ∀ s, m s = true → op.Legal (ρ s)) :
    Controlled raw c past w (maskValue m (fun s => op.eval (ρ s)) 0) := by
  cases op with
  | literal w z =>
    have hz := Controlled.constant (raw := raw) (c := c) past w z
    have ho := Controlled.constant (raw := raw) (c := c) past w 0
    simpa [maskValue, eval] using hm.mux hz ho
  | add r t =>
    convert (known _ r).add (known _ t) using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, maskValue, eval]
  | sub r t =>
    convert (known _ r).sub (known _ t) using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, maskValue, eval]
  | mul r t =>
    convert (known _ r).mul (known _ t) using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, maskValue, eval]
  | @inverse w r =>
    let x : S → Word w := fun s => ρ s w r
    have one : Controlled raw c past w (fun _ => (1 : Word w)) := by
      simpa using Controlled.constant (raw := raw) (c := c) past w 1
    have zero : Controlled raw c past w (fun _ => (0 : Word w)) := by
      simpa using Controlled.constant (raw := raw) (c := c) past w 0
    have operand : Controlled raw c past w (maskValue m x 1) := by
      convert hm.mux (known w r) one using 1
      funext s
      by_cases hs : m s = true <;> simp [x, hs, maskValue]
    have inverse : Controlled raw c past w (maskValue m (fun s => wordInverse (x s)) 1) := by
      apply operand.reciprocal
      intro s
      by_cases hs : m s = true
      · simpa [maskValue, hs, x, Legal] using legal s hs
      · simp [maskValue, hs]
    convert hm.mux inverse zero using 1
    funext s
    by_cases hs : m s = true <;> simp [x, hs, maskValue, eval]
  | project hw r =>
    convert (known _ r).project hw using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, maskValue, eval]
  | sectionWord hw hc r =>
    convert (known _ r).section hw hc using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, maskValue, eval]

theorem Quot.certify {Γ past m ρ a w} (d : Quot Γ a w) (known : Known raw c past m ρ)
    (legal : ∀ s, m s = true → d.Legal (ρ s)) :
    Controlled raw c (a :: past) w (maskValue m (fun s => d.eval (ρ s)) 0) := by
  have num := known _ d.numerator
  have exactAt : ∀ s, 2 ^ d.exponent ∣ (maskValue m (fun s => ρ s _ d.numerator) 0 s).val := by
    intro s
    by_cases hs : m s = true
    · simpa [maskValue, hs, Legal] using legal s hs
    · simp [maskValue, hs]
  convert num.quotient d.fits exactAt using 1
  funext s
  by_cases hs : m s = true <;> simp [hs, maskValue, eval, publicShift]

/-- Construct the frozen `Controlled` certificate for the same schedule and
output width. Only actual path legality is needed. -/
theorem Prog.compile {Γ future w} (p : Prog c Γ future w) {past m} (ρ : S → Env Γ)
    (hm : Visible raw c past m) (known : Known raw c past m ρ)
    (safe : ∀ s, m s = true → p.Safe (ρ s)) :
    Controlled raw c (future.reverse ++ past) w (maskValue m (fun s => p.eval (ρ s)) 0) := by
  induction p generalizing past m with
  | ret r => exact carry (known _ r) _
  | bind op k ih =>
    have opcert := op.certify hm known (fun s hs => (safe s hs).1)
    apply ih (fun s => extendEnv (ρ s) (fun _ : Unit => op.eval (ρ s))) hm _
      (fun s hs => (safe s hs).2)
    intro w r
    cases r with
    | old old => exact known _ old
    | fresh j => exact opcert
  | @dispatch Γ future h w hc r k ih =>
    let f : S → Word h := fun s => ρ s h r
    have branches (b : Word h) : Controlled raw c (future.reverse ++ past) w
        (maskValue (matchBranch m f b) (fun s => (k b).eval (ρ s)) 0) := by
      apply ih b ρ (hm.step hc f (known _ r) b) (known.branch hm hc r b)
      intro s hs
      have reached : m s = true ∧ f s = b := by
        by_cases hms : m s = true <;> simp_all [matchBranch]
      have legal := safe s reached.1
      change (k (f s)).Safe (ρ s) at legal
      simpa [reached.2] using legal
    have obs := carry (known h r) future
    have selected := Controlled.select hc obs
      (fun b => maskValue (matchBranch m f b) (fun s => (k b).eval (ρ s)) 0) branches
    convert selected using 1
    funext s
    by_cases hs : m s = true <;> simp [hs, eval, maskValue, matchBranch, f]
  | @phase Γ a future w n width batch k ih =>
    let regs (s : S) := extendEnv (ρ s) (fun j => (batch j).eval (ρ s))
    have newKnown : Known raw c (a :: past) m regs := by
      intro v r
      cases r with
      | old t => exact (known _ t).keep a
      | fresh j => exact (batch j).certify known (fun s hs => (safe s hs).1 j)
    simpa [List.reverse_cons, List.append_assoc, eval, regs] using
      ih regs (hm.keep a) newKnown (fun s hs => (safe s hs).2)

abbrev Input (I : Type) := fun _ : ℕ => I

def inputs (raw : I → S → ℤ) (s : S) : Env (Input I) := fun _ i => (raw i s : Word _)

/-- Closed-source entry point. Every sender-dependent read names a raw integer
coordinate or a register computed in the program. `L` has the frozen order. -/
theorem certified {L p} (program : Prog c (Input I) L.reverse p)
    (safe : ∀ s, program.Safe (inputs raw s)) :
    Controlled raw c L p (fun s => program.eval (inputs raw s)) := by
  have start : Known raw c [] (fun _ => true) (inputs raw) := by
    intro w i
    simpa [maskValue, inputs] using Controlled.input (raw := raw) (c := c) w i
  simpa [maskValue] using program.compile (inputs raw) (Visible.root (raw := raw) (c := c))
    start (fun s _ => safe s)

/-- A successful checked source execution yields the original target certificate. -/
theorem certified_run {L p} (program : Prog c (Input I) L.reverse p) (output : S → Word p)
    (run : ∀ s, program.run (inputs raw s) = some (output s)) : Controlled raw c L p output := by
  have spec s := (program.run_spec (inputs raw s) (output s)).mp (run s)
  have eq : (fun s => program.eval (inputs raw s)) = output := funext (fun s => (spec s).2)
  rw [← eq]
  exact certified program (fun s => (spec s).1)

section Endpoints
variable [Fintype I] [Fintype S] {J : Type} [Fintype J]

theorem polynomial {L : List ℕ} {p} (program : Prog c (Input I) L.reverse p) (output : S → Word p)
    (run : ∀ s, program.run (inputs raw s) = some (output s)) :
    ∃ v : S → Base, ∃ Q : MvPolynomial I ℚ,
      Q.totalDegree ≤ controlledDegree (Fintype.card I) (max (max p c) 1 + L.sum) c L.length ∧
      (∀ s, eval (fun i => (raw i s : ℚ)) Q = rationalMap (v s)) ∧
      (∀ s, reduce p (v s) = output s) :=
  controlled_polynomial raw c L p output (certified_run program output run)

theorem matrix {L : List ℕ} {p} (program : J → Prog c (Input I) L.reverse p) (F : Matrix S J (Word p))
    (run : ∀ j s, (program j).run (inputs raw s) = some (F s j)) :
    ∃ M : Matrix S J Base, (∀ s j, reduce p (M s j) = F s j) ∧
      Matrix.rank (fun s j => rationalMap (M s j)) ≤
        (controlledDegree (Fintype.card I) (max (max p c) 1 + L.sum) c L.length +
          Fintype.card I).choose (Fintype.card I) :=
  controlled_matrix raw c L p F (fun j => certified_run (program j) _ (run j))

theorem log_bound {L : List ℕ} [DecidableEq S] (program : S → Prog c (Input I) L.reverse 1)
    (F : Matrix S S (Word 1)) (det : F.det ≠ 0) (positive : 1 ≤ Fintype.card I)
    (run : ∀ j s, (program j).run (inputs raw s) = some (F s j)) :
    Fintype.card S ≤ 2 ^ ((Fintype.card I + 1) ^ (L.length + 1) *
      (4 + 2 * c + 3 * Nat.clog 2 (2 + Fintype.card I + (max (max 1 c) 1 + L.sum)))) :=
  full_residue_log raw c L F det positive (fun j => certified_run (program j) _ (run j))

end Endpoints

#print axioms wordInverse_unique
#print axioms wordInverse_legal
#print axioms Prog.run_spec
#print axioms Visible.keep
#print axioms Visible.mux
#print axioms carry
#print axioms Known.branch
#print axioms Op.certify
#print axioms Quot.certify
#print axioms Prog.compile
#print axioms certified
#print axioms certified_run
#print axioms polynomial
#print axioms matrix
#print axioms log_bound

end CP131.N12
