import Paper7.WordMemoryPacked
import Mathlib.Data.List.FinRange

/-! Actual gate verifier for the packed chronological memory log. Sort all
rows, check every read against the preceding equal address or zero, and AND
the local bits. The public positions, including all payload bits, are wires. -/
namespace Paper7.WordSimulation.PackedLog
open MemoryLog Bitonic Arithmetic

abbrev Row (I : Type) (b B t : ℕ) := Fin (width b B t) → I

def readRow {I : Type} {b B t : ℕ} (a : I → Bool) (row : Row I b B t) : Code b B t :=
  (bitWord (a ∘ row)).toFin

def pick {I : Type} {w : ℕ} (row : Fin w → I) (off len : ℕ) (fit : off+len≤w)
    (i : Fin len) : I := row ⟨off+i.val,by have := i.isLt; omega⟩

theorem pick_bits {I : Type} {b B t : ℕ} (a : I → Bool) (r : Row I b B t)
    (off len : ℕ) (fit : off+len≤width b B t) :
    a ∘ pick r off len fit = bits (slice (readRow a r) off len) := by
  funext i
  simp only [Function.comp_apply,pick,bits,slice,BitVec.getLsbD_extractLsb',
    decide_eq_true i.isLt,Bool.true_and,readRow,BitVec.ofFin_toFin]
  exact (bitWord_digit (a ∘ r) ⟨off+i.val,by have := i.isLt; omega⟩).symm

def addr {I : Type} {b B t : ℕ} (r : Row I b B t) := pick r (B+1+t) (b+1) le_rfl
def data {I : Type} {b B t : ℕ} (r : Row I b B t) := pick r 0 B (by unfold width; omega)
def flag {I : Type} {b B t : ℕ} (r : Row I b B t) := r ⟨B,by unfold width; omega⟩

theorem bit_eq {w : ℕ} (x y : BitVec w) :
    (∀ i, bits x i = bits y i) ↔ x=y := by
  constructor
  · intro h
    simpa using congrArg bitWord (funext h)
  · rintro rfl i
    rfl

def zeroTest {I : Type} : (w : ℕ) → (Fin w → I) → Block I Unit
  | 0,_ => .constant true
  | w+1,f => Block.combine (fun a b => !a && b) (.input (f 0))
      (zeroTest w (fun i => f i.succ))

theorem zeroTest_run {I : Type} (w : ℕ) (f : Fin w → I) (a : I → Bool) :
    (zeroTest w f).run a () = decide (∀ i, a (f i) = false) := by
  induction w with
  | zero => simp [zeroTest,Block.run]
  | succ w ih =>
    simp only [zeroTest,Block.run_combine,Block.run_input,ih,Fin.forall_fin_succ]
    cases a (f 0) <;> simp

@[simp] theorem zeroTest_cost {I : Type} (w : ℕ) (f : Fin w → I) :
    (zeroTest w f).gates = w+1 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [zeroTest,ih]

def choose {I : Type} (det eq zero : Block I Unit) : Block I Unit :=
  .seq (.fork det (.fork eq zero)) (Block.mux (.inl ()) (.inr (.inl ())) (.inr (.inr ())))

@[simp] theorem choose_run {I : Type} (d e z : Block I Unit) (a : I → Bool) :
    (choose d e z).run a () = if d.run a () then e.run a () else z.run a () := by
  simp [choose,Block.run]

@[simp] theorem choose_cost {I : Type} (d e z : Block I Unit) :
    (choose d e z).gates = d.gates+(e.gates+z.gates)+3 := rfl

def one {I : Type} {b B t : ℕ} (r : Row I b B t) (prev : Option (Row I b B t)) : Block I Unit :=
  let zero := zeroTest B (data r)
  let read := match prev with
    | none => zero
    | some p => choose (Block.equal (b+1) (addr p) (addr r)) (Block.equal B (data r) (data p)) zero
  Block.combine (· || ·) (Block.input (flag r)) read

theorem one_cost {I : Type} {b B t : ℕ} (r : Row I b B t) (p : Option (Row I b B t)) :
    (one r p).gates ≤ 2*b+3*B+9 := by
  cases p <;> simp [one] <;> omega

theorem one_run {I : Type} {b B t : ℕ} (a : I → Bool) (r : Row I b B t) (p : Option (Row I b B t)) :
    (one r p).run a () = accepts (event b B t (readRow a r))
      (prior 0 (p.map (fun y => event b B t (readRow a y))) (event b B t (readRow a r)).key) := by
  let e (s : Row I b B t) := event b B t (readRow a s)
  have payload (s : Row I b B t) : a ∘ data s = bits (e s).word := pick_bits .. 
  have keys (s : Row I b B t) : a ∘ addr s = bits (.ofFin (e s).key) := pick_bits ..
  have written (s : Row I b B t) : a (flag s) = (e s).write :=
    (bitWord_digit (a ∘ s) ⟨B,by unfold width; omega⟩).symm
  have zero (s : Row I b B t) : (zeroTest B (data s)).run a () = decide ((e s).word = 0) := by
    rw [zeroTest_run]
    apply decide_eq_decide.mpr
    change (∀ i,(a ∘ data s) i=false) ↔ _
    rw [payload]
    have bitZero (i : Fin B) : bits (0 : BitVec B) i = false := Nat.zero_testBit _
    simpa only [bitZero] using (bit_eq (e s).word 0)
  cases p with
  | none =>
    change (one r none).run a () = ((e r).write || decide ((e r).word = 0))
    simp [one,zero,written]
  | some p =>
    have addrEq : (Block.equal (b+1) (addr p) (addr r)).run a () = decide ((e p).key=(e r).key) := by
      rw [Block.run_equal]
      apply decide_eq_decide.mpr
      change (∀ i,(a ∘ addr p) i=(a ∘ addr r) i) ↔ _
      rw [keys,keys,bit_eq]
      exact BitVec.toFin_inj.symm
    have wordEq : (Block.equal B (data r) (data p)).run a () = decide ((e r).word=(e p).word) := by
      rw [Block.run_equal]
      apply decide_eq_decide.mpr
      change (∀ i,(a ∘ data r) i=(a ∘ data p) i) ↔ _
      rw [payload,payload,bit_eq]
    change (one r (some p)).run a () =
      ((e r).write || decide ((e r).word = if (e p).key=(e r).key then (e p).word else 0))
    by_cases eq : (e p).key=(e r).key <;> simp [one,addrEq,wordEq,zero,written,eq]

def checks {I : Type} {b B t : ℕ} (prev : Option (Row I b B t)) : List (Row I b B t) → Block I Unit
  | [] => .constant true
  | r::rs => Block.combine (· && ·) (one r prev) (checks (some r) rs)

theorem checks_run {I : Type} {b B t : ℕ} (a : I → Bool) (rs : List (Row I b B t)) (p : Option (Row I b B t)) :
    (checks p rs).run a () = scan 0 (p.map (fun y => event b B t (readRow a y)))
      (rs.map (fun y => event b B t (readRow a y))) := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih => simp [checks,one_run,ih,scan]

theorem checks_cost {I : Type} {b B t : ℕ} (rs : List (Row I b B t)) (p : Option (Row I b B t)) :
    (checks p rs).gates ≤ rs.length*(2*b+3*B+10)+1 := by
  induction rs generalizing p with
  | nil => simp [checks,Block.gates]
  | cons r rs ih =>
    have row := one_cost r p
    have tailBound := ih (some r)
    simp only [checks,Block.gates_combine,List.length_cons]
    rw [Nat.succ_mul rs.length]
    omega

def pins (b B t k : ℕ) : List (Row (Port k (width b B t)) b B t) :=
  (List.finRange (slots k)).map (fun i j => (i,j))

def verify (b B t k : ℕ) : Block (Port k (width b B t)) Unit :=
  .seq ((sort k).block (width b B t)) (checks none (pins b B t k))

theorem records_of_pins (b B t k : ℕ) (x : ℕ → Code b B t) :
    ((pins b B t k).map (fun y => event b B t (readRow (stimulus k (width b B t) x) y))) =
    records b B t k x := by
  simp only [pins,List.map_map,records,values]
  rw [←List.map_coe_finRange (slots k),List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp_def,readRow,stimulus]

theorem verify_correct (b B t k : ℕ) (x : ℕ → Code b B t)
    (chron : (records b B t k x).Pairwise fun a c => a.time<c.time) :
    (verify b B t k).run (stimulus k (width b B t) x) () = true ↔
      replay (fun _ => 0) (records b B t k x) = true := by
  simp only [verify,Block.run,Net.block_correct,checks_run,Option.map_none,records_of_pins]
  exact sorted_scan _ _ _ _ _ chron

theorem verify_cost (b B t k : ℕ) :
    (verify b B t k).gates ≤ (sort k).comparators*(14*(width b B t)+1) +
      (slots k)*(2*b+3*B+10)+1 := by
  have s := (sort k).block_gates (width b B t)
  have h := checks_cost (pins b B t k) none
  rw [show (pins b B t k).length = slots k by simp [pins]] at h
  change _ + _ ≤ _
  omega

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.verify_correct
#print axioms Paper7.WordSimulation.PackedLog.verify_cost
