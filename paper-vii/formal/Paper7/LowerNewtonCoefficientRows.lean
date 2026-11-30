import Paper7.LowerNewtonColumns
import Paper7.LowerNewtonCircuit

/-! The P3 triangular table feeds the odd-factor solver. A single factorial
prefix bank serves every support index and every output. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open scoped BigOperators
variable {r m p : ℕ} {last : Fin r → ℕ}

def gatherFactor (bank : FactorTable p D) : (r : ℕ) → Node r D → Work (Factor p)
  | 0, _ => ⟨one p,0⟩
  | r+1,k =>
    let t := gatherFactor bank r (fun i => k i.succ)
    ⟨combine bank.entries[k 0] t.value,t.operations+1⟩

theorem factor_spec (r D p : ℕ) (k : Node r D) :
    Represents (gatherFactor (factorials p D) r k).value (∏ i,(k i).val.factorial) ∧
      (gatherFactor (factorials p D) r k).operations=r := by
  induction r with
  | zero => simp [gatherFactor,one_represents]
  | succ r ih =>
    have tail := ih (fun i => k i.succ)
    rw [Fin.prod_univ_succ]
    exact ⟨combine_represents (factorials_value p D (k 0)) tail.1,congrArg (·+1) tail.2⟩

def coefficientRows (F : ClosedBox last → Fin m → Word p) :
    Work (Vector (Vector (Word p) m) (rows last p).length) :=
  let xs := rows last p
  let nodes := pack xs
  let t := sample F
  let bank := factorials p (height xs)
  Work.collect fun i : Fin xs.length =>
    let f := gatherFactor bank r nodes[i]
    let b := Work.collect fun j : Fin m =>
      (⟨coefficient f.value t.output[i][j],2+3*Nat.clog 2 p⟩ : Work (Word p))
    ⟨b.value,f.operations+b.operations⟩

theorem coefficient_rows_cost (F : ClosedBox last → Fin m → Word p) :
    (coefficientRows F).operations=(rows last p).length*(r+m*(2+3*Nat.clog 2 p)) := by
  simp [coefficientRows,(factor_spec ..).2]

set_option maxHeartbeats 1000000 in
theorem coefficient_row (F : ClosedBox last → Fin m → Word p) (hF : CoordinateGates p F)
    (i : Fin (rows last p).length) (j : Fin m) :
    (factorialWeight (rows last p)[i] : Word p)*(coefficientRows F).value[i][j]=
      column F (rows last p)[i] j := by
  let k := (rows last p)[i]
  obtain ⟨P,hP⟩ := wordGate_representation (hF j)
  obtain ⟨b,hb⟩ := factorial_dvd_polynomial_difference P k
  have solved : ∃ t : Word p, (factorialWeight k : Word p)*t=column F k j := by
    refine ⟨(b : Word p),?_⟩
    rw [column_of_polynomial F j P hP k,hb,Int.cast_mul,Int.cast_natCast]
  let xs := rows last p
  let fac := gatherFactor (factorials p (height xs)) r (pack xs)[i]
  have rep : Represents fac.value (factorialWeight k) := by
    simpa [fac,xs,k,factorialWeight,pack] using (factor_spec r _ p (pack xs)[i]).1
  have eq := coefficient_correct fac.value rep (column F k j) solved
  have read : (coefficientRows F).value[i][j] = coefficient fac.value (sample F).output[i][j] := by
    simp [coefficientRows,Work.collect,fac,xs]
  have sampleValue : (sample F).output[i][j]=column F k j := columns F hF i j
  exact (congrArg (fun v : Word p => (factorialWeight k : Word p)*v)
    (read.trans (congrArg (coefficient fac.value) sampleValue))).trans eq

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.coefficient_row
#print axioms Paper7.LowerNewton.FactorialSupport.coefficient_rows_cost
