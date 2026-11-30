import Paper7.FinitePrecisionSmithEquation

/-! A charged solve using the stored elimination data. Chronological free
coordinates are explicit inputs. Setting them all to zero selects one answer. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open TreeDescent.Elimination TreeDescent.Elimination.Computation

def shifted {p : ℕ} (s : ℕ) (x : Word p) : Word p := ((x.val <<< s : ℕ) : Word p)

theorem shifted_value {p : ℕ} (s : ℕ) (x : Word p) : shifted s x=(2 : Word p)^s*x := by
  simp [shifted,Nat.shiftLeft_eq,mul_comm]

def leading {p m n : ℕ} (g : Step p m n) (b t : Word p) :=
  (primitive (shift g.exponent b)).bind fun d => (primitive (d*g.inv)).bind fun y =>
  (primitive (shifted (p-g.exponent) t)).bind fun v => primitive (y+v)

def restore {p m n : ℕ} (g : Step p m n) (a : Word p) (z : Vec p n) :=
  (sumSteps n (fun j => primitive (g.row j*z j))).bind fun dot =>
  (primitive (a-dot)).map fun head => perm g.spot.2 (Fin.cons head z)

theorem restore_steps {p m n : ℕ} (g : Step p m n) (a : Word p) (z : Vec p n) :
    (restore g a z).steps=2*n+1 := by
  change (sumSteps n _).steps+1=_
  rw [sum_steps n 1 _ (fun _ => rfl)]
  omega

theorem restore_values {p m n : ℕ} (g : Step p m n) (a : Word p) (z : Vec p n) :
    transformedHead g (perm g.spot.2 (restore g a z).value) = a ∧
    lastCoords (perm g.spot.2 (restore g a z).value) = z := by
  let d := (sumSteps n (fun j => primitive (g.row j*z j))).value
  change transformedHead g (perm g.spot.2 (perm g.spot.2 (Fin.cons (a-d) z))) = a ∧ lastCoords (perm g.spot.2 (perm g.spot.2 (Fin.cons (a-d) z))) = z
  rw [perm_perm]
  refine ⟨?_,rfl⟩
  change (a-(sumSteps n (fun j => primitive (g.row j*z j))).value)+(∑ j, g.row j*z j)=a
  rw [sum_value]
  exact sub_add_cancel _ _

theorem restore_unique {p m n : ℕ} (g : Step p m n) (x : Vec p (n+1)) :
    (restore g (transformedHead g (perm g.spot.2 x)) (lastCoords (perm g.spot.2 x))).value=x := by
  have e := restore_values g (transformedHead g (perm g.spot.2 x)) (lastCoords (perm g.spot.2 x))
  generalize h : (restore g (transformedHead g (perm g.spot.2 x)) (lastCoords (perm g.spot.2 x))).value = y at e ⊢
  have equal : perm g.spot.2 y=perm g.spot.2 x := by
    funext i
    cases i using Fin.cases with
    | zero =>
      have sums := congrArg (fun v : Vec p n => ∑ j, g.row j*v j) e.2
      have head := e.1
      change perm g.spot.2 y 0 + (∑ j, g.row j * lastCoords (perm g.spot.2 y) j) = perm g.spot.2 x 0 + (∑ j, g.row j * lastCoords (perm g.spot.2 x) j) at head
      dsimp only at sums
      rw [sums] at head
      exact add_right_cancel head
    | succ j => exact congrFun e.2 j
  simpa only [perm_perm] using congrArg (perm g.spot.2) equal

theorem leading_fiber {p m n : ℕ} {B : Rect p (m+1) (n+1)} {g : Step p m n}
    (h : Correct B g) (b z : Word p) (possible : ∃ x, placed B g.spot 0 0*x=b) :
    placed B g.spot 0 0*z=b ↔ ∃ t, z=(leading g b t).value := by
  let a := placed B g.spot 0 0
  have div : order a≤order b := (divides_iff a b).mp (by
    obtain ⟨x,hx⟩ := possible
    exact ⟨x,hx.symm⟩)
  have unit : unitPart a*inversePart a=1 := unit_mul_inverse a
  have recover (v : Word p) : a*v=unitPart a*((2 : Word p)^order a*v) := by
    calc
      _ = ((2 : Word p)^order a*unitPart a)*v := congrArg (fun u => u*v) (reconstruct a).symm
      _ = _ := by ring
  have convert (v : Word p) : a*v=b ↔ (2 : Word p)^order a*v=inversePart a*b := by
    rw [recover]
    constructor
    · intro h'
      calc
        _ = (unitPart a*inversePart a)*((2 : Word p)^order a*v) := by rw [unit,one_mul]
        _ = inversePart a*(unitPart a*((2 : Word p)^order a*v)) := by ring
        _ = _ := by rw [h']
    · intro h'
      rw [h',←mul_assoc,unit,one_mul]
  have seed := (convert (quotient a b)).mp (mul_quotient a b div)
  change a*z=b ↔ _
  rw [convert]
  have bound : order a ≤ p := order_le p a.val
  rw [coordinate_fiber bound z (quotient a b) _ seed]
  apply exists_congr
  intro t
  change _ ↔ z=shift g.exponent b*g.inv+shifted (p-g.exponent) t
  rw [h.exp,h.inv_eq,shifted_value]
  rfl

def solve (p : ℕ) : (n : ℕ) → Rect p n n → Vec p n → Vec p n → Computation (Vec p n)
  | 0, _, _, _ => pure Fin.elim0
  | n+1, B, b, t => (step B).bind fun g =>
    let v := perm g.spot.1 b
    (residualRhs g v).bind fun c => (leading g (v 0) (t 0)).bind fun a =>
    (solve p n g.tail c (lastCoords t)).bind fun z => restore g a z

theorem solve_cubic {p : ℕ} (n : ℕ) (B : Rect p n n) (b t : Vec p n) :
    (solve p n B b t).steps ≤ 12*(n+1)^3 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let g := (step B).value
    let v := perm g.spot.1 b
    let c := (residualRhs g v).value
    let a := (leading g (v 0) (t 0)).value
    let z := (solve p n g.tail c (lastCoords t)).value
    change (step B).steps+((residualRhs g v).steps+(4+((solve p n g.tail c (lastCoords t)).steps+(restore g a z).steps)))≤_
    rw [residual_steps,restore_steps]
    have hs := step_cost B
    have ht := ih g.tail c (lastCoords t)
    nlinarith

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.solve_cubic
#print axioms Paper7.FinitePrecision.SmithDigits.leading_fiber
