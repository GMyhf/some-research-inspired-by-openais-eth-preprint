import Paper7.AlgebraTwoPrinted
import Paper7.AlgebraPermissionBudget
import Paper7.AlgebraPositiveTours
import Paper7.MainLayoutParameters

/-! The retained-word alphabets at the printed one-route schedules.
The original occurrence-cloned formula supplies both the variable count
n and the variables-plus-clauses size s. -/

namespace Paper7.PermissionSchedule

open DefinitionalCNF OrdinaryPermissions HCPermissions OccurrenceCycle FixedClause
open PhysicalCells TwoPrinted MainLayout Filter
open scoped Classical Topology

def mainSize (n : ℕ) : ℕ :=
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  groups L ν ^ timeNodes L ν

def appendixDepth (s : ℕ) := Nat.clog 2 s / 131072
def appendixSize (s : ℕ) := 64 ^ appendixDepth s

set_option exponentiation.threshold 5000 in
theorem appendix (s : ℕ) (positive : 0 < s) :
    (appendixSize s)^4 = 64^(2*(2*appendixDepth s)) ∧ (appendixSize s)^4000 ≤ s := by
  constructor
  · unfold appendixSize; rw [←pow_mul]; congr 1; omega
  · by_cases single : s = 1
    · subst s; simp [appendixSize,appendixDepth]
    let logS := Nat.clog 2 s
    have powLower := Nat.pow_pred_clog_lt_self (b := 2) (by decide : 1 < 2) (by omega : 1 < s)
    have exp : 6 * (logS / 131072) * 4000 ≤ logS - 1 := by omega
    change ((2^6 : ℕ)^(logS / 131072))^4000 ≤ s
    rw [←pow_mul, ←pow_mul]
    rw [←Nat.mul_assoc]
    exact (Nat.pow_le_pow_right (by decide) exp).trans powLower.le

theorem main (n : ℕ) (positive : 1 < n) : (mainSize n)^256 ≤ 2*n := by
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  let r := groups L ν
  let Q := timeNodes L ν
  change (r^Q)^256 ≤ _
  by_cases zero : ν = 0
  · have q : Q = 0 := by simp [Q,timeNodes,zero]
    simp [q]; omega
  have vp : 0 < ν := by omega
  have gap : r^2 ≤ L := (Nat.le_mul_of_pos_right (r^2) (pow_pos vp 4)).trans (group_max L ν vp).1
  have rh : r^2 ≤ 2^ν := gap.trans (Nat.le_pow_clog (by decide) L)
  have qh : 128*ν*Q ≤ L := Nat.mul_div_le L _
  have exp : ((2^ν)^Q)^128 ≤ 2^L := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [qh])
  have close : 2^L ≤ 2*n := by
    have lp : 0 < L := Nat.clog_pos (by decide) positive
    have l : L - 1 + 1 = L := by omega
    calc
      _ = 2 * 2^(L-1) := by rw [←pow_succ',l]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) positive).le
  calc
    _ = ((r^2)^Q)^128 := by simp only [←pow_mul]; congr 1; omega
    _ ≤ ((2^ν)^Q)^128 := Nat.pow_le_pow_left (Nat.pow_le_pow_left rh _) _
    _ ≤ 2*n := exp.trans close

private theorem clause_bound {V : Type} (F : CNF V) (m : model F) : F.length ≤ lengthSum F := by
  rcases m with ⟨x,h⟩
  induction F with
  | nil => rfl
  | cons c F ih =>
    have nz : c ≠ [] := by rintro rfl; have := h [] (List.mem_cons_self ..); simp [clauseValue] at this
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have one := List.length_pos_iff.mpr nz
    change F.length+1 ≤ c.length+lengthSum F
    omega

variable {N : ℕ} (root : Fin N) (seed : Pins N → Bool)

noncomputable abbrev n := Fintype.card (Variables root)
noncomputable abbrev size := n root + (Host root seed).length

theorem shape (large : 2 ≤ N) :
    N ≤ n root ∧ size root seed ≤ 2*lengthSum (Host root seed) := by
  cases N with
  | zero => exact root.elim0
  | succ z =>
    let S := template (K := printedK (z+1)) (HCSwitch.loopless (z+1)) root
    let rep (_ : CopyCuts.Edge (z+1)) : Fin (printedK (z+1)) := ⟨0,PrintedWidths.positive_copies _⟩
    let tour := TourSampling.sampled (1 : TourSampling.Order z)
    let pinSigns : Pins (z+1) → Bool := bits (fun _ => true)
      (fun e j => if j = rep e then TourSampling.available tour e else true)
    have count : Fintype.card (model (Host root pinSigns)) = 1 := TourSampling.has_one root large rep tour
    have m : Nonempty (model (Host root pinSigns)) := Fintype.card_pos_iff.mp (by omega)
    have same := HCPermissions.invariant (HCSwitch.loopless (z+1)) root seed pinSigns
    have clauses : (Host root seed).length ≤ lengthSum (Host root seed) := by
      have number := congrArg List.length same
      simp only [incidences,List.length_map] at number
      change (Host root seed).length = (Host root pinSigns).length at number
      rw [number,size_same same]
      exact clause_bound _ m.some
    have nv : n root ≤ lengthSum (Host root seed) := by
      have counted : n root = lengthSum S := copy_count S
      have painted : lengthSum (sourceAt S (atPos S seed)) = lengthSum S := by
        simp only [lengthSum, sourceAt, List.map_ofFn, Function.comp_def, List.length_ofFn]
        exact congrArg List.sum (List.ofFn_getElem_eq_map S List.length)
      rw [counted,←painted]
      change lengthSum (sourceAt S (atPos S seed)) ≤ lengthSum (sourceAt S (atPos S seed) ++ implications S)
      simp [lengthSum]
    have low := (PermissionPacking.original_size root seed).1
    change 3 * PhysicalCells.P (N := z+1) (K := printedK (z+1)) ≤ n root at low
    rw [pin_dimension,edge_dimension] at low
    have pinPos := PrintedWidths.positive_copies (z+1)
    have e : z+1 ≤ (z+1)*(z+1-1) := Nat.le_mul_of_pos_right _ (by omega)
    have ep : (z+1)*(z+1-1) ≤ (z+1)*(z+1-1)*printedK (z+1) := Nat.le_mul_of_pos_right _ pinPos
    exact ⟨by omega,by unfold size; omega⟩

#print axioms appendix
#print axioms main
#print axioms shape

end Paper7.PermissionSchedule
