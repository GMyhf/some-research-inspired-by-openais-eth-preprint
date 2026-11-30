import Paper7.LowerNewtonCacheCost
import Paper7.NewtonDenseBitBill
import Paper7.NativeDfsFileBounds

/-! A single polynomial bounds preprocessing outside the measured source and
ambient encoding calls. It depends on binary coordinate lengths, precision,
output width and the number of actual retained nodes. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open Paper7.NativeDfsActive.Storage
open scoped BigOperators

structure Problem where
  r : ℕ
  outputs : ℕ
  p : ℕ
  positive : 0<p
  last : Fin r → ℕ
  program : ClosedBox last → Fin outputs → Word p

def count (s : Problem) := (rows s.last s.p).length
def bits (s : Problem) := ∑ i,(s.last i).size
def scale (s : Problem) := s.r+s.outputs+s.p+count s+bits s+3

def wordPasses (s : Problem) :=
  let xs := rows s.last s.p
  let d := height xs
  let front := factorials s.p (2*s.p-1)
  let back := factorials s.p d
  let tab := sample s.program
  (found s.last s.p).steps + front.modularProducts+front.bitTests+
    back.modularProducts+back.bitTests + (s.r+1)*xs.length+
    tab.pascalAdditions+tab.substitutionOps+(coefficientRows s.program).operations+
    (compiled s.program).gates

def outsideBits (s : Problem) :=
  let U := scale s
  let K := count s
  let w := 8*(U+1)
  wordPasses s*AddressArithmetic.schoolbook w +
    K*s.outputs*(1+K*(nodeFee s.last+2)) +
    K*s.outputs*(WordSimulation.inverseCircuit s.p (Nat.clog 2 s.p)).gates

theorem node_fee_le (s : Problem) :
    nodeFee s.last ≤ s.r*(3*bits s+2+2*bits s*(bits s+1))+s.r+1 := by
  unfold nodeFee
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i : Fin s.r, (3*bits s+2+2*bits s*(bits s+1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (s.last i).size≤bits s :=
        Finset.single_le_sum (f:=fun j => (s.last j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      gcongr
    _ = _ := by simp

theorem words_small : Small scale wordPasses := by
  have R : Small scale Problem.r := (Small.same scale).of_le fun s => by unfold scale; omega
  have M : Small scale Problem.outputs := (Small.same scale).of_le fun s => by unfold scale; omega
  have P : Small scale Problem.p := (Small.same scale).of_le fun s => by unfold scale; omega
  have B : Small scale count := (Small.same scale).of_le fun s => by unfold scale; omega
  let C := Small.const scale
  have DFS : Small scale (fun s => (found s.last s.p).steps) :=
    (((R.add (C 1)).mul (((C 2).mul P).add (C 3))).mul B).of_le fun s =>
      (work s.last s.p s.positive).trans (by change (s.r+1)*(2*s.p-1+3)*(rows s.last s.p).length ≤ (s.r+1)*(2*s.p+3)*(rows s.last s.p).length; gcongr; omega)
  have D : Small scale (fun s => height (rows s.last s.p)) := B.of_le fun s => true_height s.last s.p
  have prod₁ : Small scale (fun s => (factorials s.p (2*s.p-1)).modularProducts) :=
    ((C 2).mul P).of_le fun s => by rw [(factorials_cost ..).1]; omega
  have scan₁ : Small scale (fun s => (factorials s.p (2*s.p-1)).bitTests) :=
    ((C 2).mul ((C 2).mul P)).of_le fun s => (factorials_linear ..).trans (by omega)
  have prod₂ : Small scale (fun s => (factorials s.p (height (rows s.last s.p))).modularProducts) :=
    D.of_le fun s => (factorials_cost ..).1.le
  have scan₂ : Small scale (fun s => (factorials s.p (height (rows s.last s.p))).bitTests) :=
    ((C 2).mul D).of_le fun s => factorials_linear ..
  have tableA : Small scale (fun s => (sample s.program).pascalAdditions) :=
    (D.mul D).of_le fun s => by rw [(costs s.program).2.1,pow_two]
  have tableS : Small scale (fun s => (sample s.program).substitutionOps) :=
    ((B.mul B).mul (R.add ((C 2).mul M))).of_le fun s => by
      rw [(costs s.program).2.2]
      apply Nat.mul_le_mul_right
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have log : Small scale (fun s => Nat.clog 2 s.p) := P.of_le fun s =>
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have coeff : Small scale (fun s => (coefficientRows s.program).operations) :=
    (B.mul (R.add (M.mul ((C 2).add ((C 3).mul log))))).of_le fun s => (coefficient_rows_cost s.program).le
  have gates : Small scale (fun s => (compiled s.program).gates) :=
    (((C 3).mul ((R.add M).add (C 1))).mul B).of_le fun s => gate_cost s.program
  exact (((((((((DFS.add prod₁).add scan₁).add prod₂).add scan₂).add ((R.add (C 1)).mul B)).add tableA).add tableS).add coeff).add gates)

theorem polynomial_bits : Small scale outsideBits := by
  have R : Small scale Problem.r := (Small.same scale).of_le fun s => by unfold scale; omega
  have M : Small scale Problem.outputs := (Small.same scale).of_le fun s => by unfold scale; omega
  have P : Small scale Problem.p := (Small.same scale).of_le fun s => by unfold scale; omega
  have B : Small scale count := (Small.same scale).of_le fun s => by unfold scale; omega
  have L : Small scale bits := (Small.same scale).of_le fun s => by unfold scale; omega
  let C := Small.const scale
  have W := (C 8).mul ((Small.same scale).add (C 1))
  have arithmetic : Small scale (fun s => AddressArithmetic.schoolbook (8*(scale s+1))) :=
    (W.polynomial 80 2).of_le fun s => (AddressArithmetic.fees _).2.1
  have nodes : Small scale (fun s => nodeFee s.last) :=
    (((R.mul ((((C 3).mul L).add (C 2)).add (((C 2).mul L).mul (L.add (C 1))))).add R).add (C 1)).of_le node_fee_le
  have inverse : Small scale (fun s => (WordSimulation.inverseCircuit s.p (Nat.clog 2 s.p)).gates) :=
    ((C 2).add (P.mul (P.polynomial 80 2))).of_le fun s =>
      (binaryInverse_gates s.p).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt Nat.lt_two_pow_self))) 2)
  exact ((words_small.mul arithmetic).add ((B.mul M).mul ((C 1).add (B.mul (nodes.add (C 2)))))).add
    ((B.mul M).mul inverse)

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.words_small
#print axioms Paper7.LowerNewton.FactorialSupport.polynomial_bits
