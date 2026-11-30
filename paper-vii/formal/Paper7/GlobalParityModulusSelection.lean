import Paper7.GlobalParityWordEuclid
import Paper7.GlobalParityCandidateTrials
import Paper7.NormalBarrierBinaryModulusScan

/-! Exact-degree random-modulus selection. Each candidate is its own binary
coefficient row. A failed scan rejects, even if a later field would have
produced a nonzero answer. The empty test list also handles degree one. -/
namespace Paper7.GlobalParityModulusSelection
open Polynomial GlobalParityExactDegree GlobalParityModularFrobenius GlobalParityWordEuclid
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis

/-- Append the next coefficient, keeping the least significant coefficient first. -/
def appendTop (r : Row k) (b : ZMod 2) : Row (k+1) := packed (Fin.lastCases b (entry r))

theorem top_value (r : Row k) (b : ZMod 2) :
    polyWord (appendTop r b) = C b * X^k + polyWord r := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_X_pow]
  by_cases low : j<k
  · rw [if_neg low.ne, mul_zero, zero_add, polyWord, fromFn_coeff_low _ (by omega),
      appendTop, entry_packed, polyWord, fromFn_coeff_low _ low]
    exact Fin.lastCases_castSucc ⟨j,low⟩
  · by_cases atTop : j=k
    · subst j
      rw [if_pos rfl, mul_one, polyWord, fromFn_coeff_low _ (by omega),
        appendTop, entry_packed, polyWord, fromFn_coeff_high _ le_rfl, add_zero]
      exact Fin.lastCases_last
    · rw [if_neg atTop, mul_zero, zero_add, polyWord, fromFn_coeff_high _ (by omega),
        polyWord, fromFn_coeff_high _ (by omega)]

def checkDegree (v : Row (n+1)) (j : ℕ) : Bool :=
  let g := rounds (appendTop v 1, appendTop (difference v j) 0) (2*(n+1)+1)
  decide (rowHeight g.1=1 ∨ rowHeight g.2=1)

theorem check_degree (v : Row (n+1)) (j : ℕ) :
    checkDegree v j=true ↔ IsCoprime (divisor v) (frobeniusTest j) := by
  let a := (appendTop v 1, appendTop (difference v j) 0)
  have initial : readPair a=(divisor v,polyWord (difference v j)) := by
    simp [a,readPair,top_value,divisor]
  have e := (rounds_exact a (2*(n+1)+1)).trans (congrArg (fun s => GlobalParityPolynomialEuclid.run s (2*(n+1)+1)) initial)
  unfold checkDegree
  rw [decide_eq_true_eq, one_height, one_height]
  change (readPair (rounds a _)).1=1 ∨ (readPair (rounds a _)).2=1 ↔ _
  rw [e]; exact bounded_decision v j

/-- The second component counts modular multiplications and Euclid rounds. -/
def obstruction (v : Row (n+1)) (j : Fin ((n+1)/2)) : Bool × ℕ :=
  (!(checkDegree v (j.val+1)), (j.val+1)+(2*(n+1)+1))

def check (v : Row (n+1)) : Bool × ℕ :=
  let s := scan (obstruction v)
  (s.hit.isNone,s.work)

theorem check_exact (v : Row (n+1)) : (check v).1=true ↔ Irreducible (divisor v) := by
  rw [coprime_criterion (divisor_monic v) (by rw [divisor_degree]; omega), divisor_degree]
  change (scan (obstruction v)).hit.isNone=true ↔ _
  rw [Option.isNone_iff_eq_none, scan_none]
  constructor
  · intro no d pos inside
    let j : Fin ((n+1)/2) := ⟨d-1,by omega⟩
    have good : checkDegree v (j.val+1)=true := by simpa [obstruction] using no j
    have eq : j.val+1=d := by dsimp [j]; omega
    rw [eq] at good
    exact (check_degree v _).mp good
  · intro good j
    simp only [obstruction, Bool.not_eq_false']
    exact (check_degree v _).mpr (good _ (Nat.succ_pos _) j.isLt)

def candidateCap (m : ℕ) := (m/2)*((m/2)+(2*m+1))

theorem check_cost (v : Row (n+1)) : (check v).2≤candidateCap (n+1) := by
  apply (scan_cost (obstruction v) _ _).2
  intro j; change j.val+1+_≤_; have := j.isLt; omega

def coeffRow (u : Bits m) : Row m := packed (fun j => GlobalParityRawSamples.bitEquiv.symm (u j))

def select (u : Fin r → Bits (n+1)) := scan (fun i => check (coeffRow (u i.rev)))

theorem selected {u : Fin r → Bits (n+1)} {i : Fin r} (hit : (select u).hit=some i) :
    Irreducible (modulus (u i.rev)) := (check_exact _).mp (scan_some _ hit)

theorem rejected (u : Fin r → Bits (n+1)) : (select u).hit=none ↔ ∀ i, u i ∉ successful (n+1) := by
  rw [select,scan_none]
  have eq (a : Bits (n+1)) : (check (coeffRow a)).1=false ↔ a∉successful (n+1) := by
    rw [Bool.eq_false_iff]
    apply not_congr
    exact (check_exact _).trans (by simp [successful,modulus,coeffRow])
  exact ⟨fun h i => (eq _).mp (by simpa using h i.rev),fun h i => (eq _).mpr (h _)⟩

theorem select_cost (u : Fin (8*(n+1)) → Bits (n+1)) :
    (select u).calls≤8*(n+1) ∧ (select u).work≤8*(n+1)*candidateCap (n+1) :=
  scan_cost _ _ (fun _ => check_cost _)

theorem rejection_bound (n : ℕ) (hn : 0<n) :
    (Fintype.card {u : Fin (8*(n+1)) → Bits (n+1) // (select u).hit=none} : ℝ) /
      Fintype.card (Fin (8*(n+1)) → Bits (n+1)) ≤ Real.exp (-4) := by
  classical
  let eq : {u : Fin (8*(n+1)) → Bits (n+1) // (select u).hit=none} ≃ misses (n+1) (8*(n+1)) :=
    Equiv.subtypeEquivRight (fun u => rejected u)
  have same := congrArg (fun t : ℕ => (t:ℝ)/Fintype.card (Fin (8*(n+1))→Bits (n+1))) (Fintype.card_congr eq)
  exact same.le.trans (all_miss_bound _ (by omega))

#print axioms check_exact
#print axioms rejection_bound
end Paper7.GlobalParityModulusSelection
