import Paper7.AlgebraPermissionDigits
import Paper7.SharedCircuit

/-! A promise program with exactly one source word. Reads are downward
projections of that word. All intermediate widths are bounded, and a
quotient can be used only when its actual numerator is divisible at
every point of the original permission cube. -/

namespace Paper7.PermissionDecoder

open FinitePrecision PermissionDigits PermissionBudget PermissionPacking
open scoped BigOperators Classical

variable {X I : Type} {q : ℕ}

inductive Gate (raw : X → Fin (2 ^ q)) : ℕ → (w : ℕ) → (X → Word w) → Prop
  | input (w : ℕ) (hw : w ≤ q) : Gate raw 0 w (fun x => ((raw x).val : Word w))
  | constant (d w : ℕ) (z : ℤ) (hw : w ≤ q) : Gate raw d w (fun _ => (z : Word w))
  | add {d w f g} : Gate raw d w f → Gate raw d w g → Gate raw d w (fun x => f x + g x)
  | sub {d w f g} : Gate raw d w f → Gate raw d w g → Gate raw d w (fun x => f x - g x)
  | mul {d w f g} : Gate raw d w f → Gate raw d w g → Gate raw d w (fun x => f x * g x)
  | reciprocal {d w f g} : Gate raw d w f → (∀ x, f x * g x = 1) → Gate raw d w g
  | project {d w v f} (h : v ≤ w) : Gate raw d w f → Gate raw d v (fun x => narrow h (f x))
  | divide {d w a f} : Gate raw d (a + w) f → (∀ x, 2 ^ a ∣ (f x).val) →
      Gate raw (d + 1) w (fun x => publicShift w a (f x))
  | delay {d w f} : Gate raw d w f → Gate raw (d + 1) w f

theorem delay {raw : X → Fin (2 ^ q)} {d w f} (g : Gate raw d w f) (t : ℕ) :
    Gate raw (d + t) w f := by
  induction t with
  | zero => exact g
  | succ t ih => exact ih.delay

theorem substitute {side : I → ℕ} (point : X → Box side) {d M : ℕ} {raw : X → Fin (2 ^ q)}
    (room : M ≤ q) (inputs : ∀ w, w ≤ M → ∀ i, Gate raw d w (fun x => ((point x i).val : Word w)))
    {n w f} (g : Limited side (strictWidth M) n w f) : Gate raw (d + n) w (fun x => f (point x)) := by
  induction g with
  | input n w i ok => exact delay (inputs w ok i) n
  | constant n w z ok => exact .constant _ _ _ ((show w ≤ M from ok).trans room)
  | add _ _ _ a b => exact a.add b
  | sub _ _ _ a b => exact a.sub b
  | mul _ _ _ a b => exact a.mul b
  | reciprocal _ good _ a => exact a.reciprocal (fun x => good (point x))
  | project h _ _ a => exact a.project h
  | divide _ good _ a => exact a.divide (fun x => good (point x))
  | delay _ a => exact a.delay

def payload (raw : X → Fin (2 ^ q)) (w : ℕ) (x : X) := ((raw x).val - 1) / 2 ^ w

theorem first_division (raw : X → Fin (2 ^ q)) {w r : ℕ} (room : w + r ≤ q)
    (positive : ∀ x, 0 < (raw x).val) (legal : ∀ x, 2 ^ w ∣ (raw x).val - 1) :
    Gate raw 1 r (fun x => (payload raw w x : Word r)) := by
  let pre (x : X) : Word (w + r) := ((raw x).val : Word (w + r)) - 1
  have numerator : Gate raw 0 (w + r) pre :=
    (Gate.input _ room).sub (by simpa using Gate.constant (raw := raw) 0 (w+r) 1 room)
  have identity (x : X) : pre x = (((raw x).val - 1 : ℕ) : Word (w+r)) := by
    rw [Nat.cast_sub (positive x), Nat.cast_one]
  have shifted (x : X) : 2 ^ w ∣ (pre x).val ∧ publicShift r w (pre x) = (payload raw w x : Word r) := by
    have v := (wordShift_iff r w (payload raw w x : ℤ) (pre x)).mpr
    have h : ((pre x).val : ℤ) ≡ (2 : ℤ)^w * (payload raw w x : ℤ) [ZMOD (2 : ℤ)^(w+r)] := by
      rw [identity, ZMod.val_natCast]
      have natural : ((raw x).val - 1) % (2^(w+r)) ≡ 2^w * payload raw w x [MOD 2^(w+r)] := by
        dsimp only [payload]
        rw [Nat.mul_div_cancel' (legal x)]
        exact Nat.mod_modEq _ _
      exact_mod_cast natural
    simpa only [Int.cast_natCast] using v h
  exact (funext fun x => (shifted x).2) ▸ numerator.divide (fun x => (shifted x).1)

variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] {w u out : ℕ}

theorem positive (two : 2 * w ≤ q) (hw : 0 < w) (index : P ≃ Fin w) (owner : P → A) (x : P → Bool) :
    0 < (high q index owner x).val := by
  let base := 2 ^ w
  have divides : base * base ∣ 2 ^ q := by
    dsimp only [base]; rw [←pow_add]; exact pow_dvd_pow _ (by omega)
  have value := congrArg ZMod.val (low_word index owner x)
  rw [ZMod.val_natCast, ReadoutPacking.packed_val hw] at value
  have low : (high q index owner x).val % (base * base) = 1 + base * number index x :=
    (Nat.mod_mod_of_dvd _ divides).trans value
  by_contra! zero
  rw [Nat.le_zero.mp zero, Nat.zero_mod] at low
  omega

theorem digit (two : 2 * w ≤ q) (hw : 0 < w) (index : P ≃ Fin w) (owner : P → A)
    (x : P → Bool) (p : P) :
    (payload (high q index owner) w x).testBit (index p).val = x p := by
  have decode := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply (bits index x)) (index p))
  change number index x / 2 ^ (index p).val % 2 = (bits index x (index p)).val at decode
  simp only [bits, Equiv.symm_apply_apply, PermissionPacking.digit] at decode
  have en := congrArg (fun v : ℕ => (v.testBit (index p).val).toNat) (quotient q two hw index owner x).2
  simp only [Nat.testBit_mod_two_pow, decide_eq_true (index p).isLt, Bool.true_and] at en
  apply (by decide : Function.Injective Bool.toNat)
  exact en.trans (by simpa only [Nat.toNat_testBit] using decode)

theorem packed_literal (two : 2 * w ≤ q) (hw : 0 < w) (hu : 0 < u) (budget : out + loss w u ≤ q)
    (index : P ≃ Fin w) (owner : P → A) (p : P) :
    Gate (high q index owner) (1 + blocks w u) out (fun x => ((x p).toNat : Word out)) := by
  let raw := high q index owner
  let pt (x : P → Bool) : Box (fun _ : Unit => 2 ^ q) := fun _ =>
    ⟨payload raw w x, (Nat.div_le_self _ _).trans_lt ((Nat.sub_le ..).trans_lt (raw x).isLt)⟩
  have begin (r : ℕ) (size : r ≤ q - w) (i : Unit) : Gate raw 1 r (fun x => ((pt x i).val : Word r)) :=
    first_division raw (by omega) (positive two hw index owner) (fun x => (quotient q two hw index owner x).1)
  have room : out + (capsFor (blocks w u) u).sum ≤ q - w := by
    simp only [capsFor, List.sum_replicate_nat, blockPrice]
    unfold loss at budget
    omega
  have bounded := trim_staged (all_literals (n := 2^q) hu (index p) out) (le_refl _) room
  have physical := substitute pt (Nat.sub_le q w) begin bounded
  have same (x : P → Bool) : ((pt x ()).val.testBit (index p).val) = x p := digit two hw index owner x p
  simpa only [narrow_self, capsFor, List.length_replicate, same] using physical

variable {N K : ℕ} {S R : Type} [CommRing S] [CommRing R]
  (root : Fin N) (seed : HCPermissions.P (K := K) (HCSwitch.loopless N) → Bool)

theorem original (large : 2 ≤ N) (copies : 0 < K)
    (G : NativeShadow.Frozen S (PermissionBudget.Net (R := R) root seed))
    (mesh : 2 * G.u ≤ G.a) (t : G.Point) (index : CopyCuts.Port N K ≃ Fin (width N K))
    (p : CopyCuts.Port N K) :
    let n := vars (K := K) root
    let q := G.index n t + 1
    let own := PermissionBudget.owner root seed G t
    Gate (high q index own) (1 + blocks (width N K) G.u) (n + 1)
      (fun x => ((x p).toNat : Word (n + 1))) := by
  let w := width N K
  have pos : 0 < w := by
    change 0 < PhysicalCells.P (N := N) (K := K)
    rw [PhysicalCells.pin_dimension, PhysicalCells.edge_dimension]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) copies
  have room := PermissionBudget.room root seed G mesh t
  exact packed_literal (by dsimp only at room; omega) pos G.hu room.2 index _ p

theorem boolean_suffix {T : Type} {raw : (T → Bool) → Fin (2 ^ q)} {d w : ℕ}
    (hw : w ≤ q) (literals : ∀ j, Gate raw d w (fun x => ((x j).toNat : Word w)))
    {n : ℕ} (p : SharedCircuit.Program (SharedCircuit.BoolGate T) n) :
    (SharedCircuit.compile (R := Word w) p).length ≤ 2 * n ∧
      ∀ i, Gate raw d w (fun x => SharedCircuit.bit (p.run (SharedCircuit.BoolGate.interpret x) i)) := by
  refine ⟨SharedCircuit.compiled_gate_count p, ?_⟩
  intro i
  induction p with
  | empty => exact i.elim0
  | push previous op ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases op with
    | input j =>
      convert literals j using 1
      funext x
      change SharedCircuit.bit (x j) = ((x j).toNat : Word w)
      cases x j <;> simp
    | constant c =>
      cases c
      · simpa using Gate.constant (raw := raw) d w 0 hw
      · simpa using Gate.constant (raw := raw) d w 1 hw
    | nand j k =>
      have one := Gate.constant (raw := raw) d w 1 hw
      have gate := one.sub ((ih j).mul (ih k))
      convert gate using 1
      funext x
      simpa only [SharedCircuit.Program.run, Fin.cases_zero, SharedCircuit.BoolGate.interpret,
        Int.cast_one] using (SharedCircuit.nand_arithmetic (R := Word w)
          (previous.run (SharedCircuit.BoolGate.interpret x) j)
          (previous.run (SharedCircuit.BoolGate.interpret x) k)).symm

#print axioms first_division
#print axioms digit
#print axioms packed_literal
#print axioms original
#print axioms boolean_suffix

end Paper7.PermissionDecoder
