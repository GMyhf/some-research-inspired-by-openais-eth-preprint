import Paper7.AlgebraPermissionLucasPower
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeDfsFileArguments

/-! A fixed original-machine file printer for the chosen signed matrix
entry, with no arithmetic values preloaded. Only measured w,d and two
input spin bits (as unary one-cell counters) enter the finite program. -/
noncomputable section
namespace Paper7.DiagonalCompose.MatrixWord
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionTransferCompute PermissionTransferFourPower PermissionTransferFourRows
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Files

def w : Term 4 := .var 0
def d : Term 4 := .var 1
def a : Term 4 := .var 2
def b : Term 4 := .var 3
def family : Family 4 := PermissionLucasPower.program PermissionTransferCompute.start w (.constant 0) d
def output : Term 4 := PermissionGaussianSchurTable.atT w
  (PermissionLucasPower.output w (.constant 0) d) (.constant 2) a b
def params (p degree : Nat) (x y : Bool) : Fin 4→Nat := ![p,degree,x.toNat,y.toNat]

theorem power_value (n : Nat) :
    PermissionTransferCompute.view (power eye PermissionTransferCompute.start n) =
      PermissionUniversalPath.mat^n := by
  induction n with
  | zero => rw [power,pow_zero,identity]
  | succ n ih => rw [power,pow_succ,product_value,ih,first]

theorem read_entry (p degree : Nat) (x y : Bool) (m : Int→Bool) :
    let v := params p degree x y
    NativeBinary.view (rows 0 m (family.rows v)) (output.eval v) p =
      NativeBinary.encode p (((PermissionUniversalPath.mat^degree) x y : Int) : FinitePrecision.Word p) := by
  let v := params p degree x y
  let q := (PermissionLucasPower.output w (.constant 0) d).eval v
  have xp : x.toNat<2 := by cases x <;> decide
  have yp : y.toNat<2 := by cases y <;> decide
  have entries := (PermissionLucasPower.computed PermissionTransferCompute.start w (.constant 0) d v m).2
  have hit := entries x.toNat y.toNat xp yp
  have loc : output.eval v = PermissionGaussianRectangle.addr p q 2 x.toNat y.toNat := by
    simp [output,PermissionGaussianSchurTable.atT,PermissionGaussianRectangle.addr,
      w,a,b,params,Term.plus,Term.times_value,Term.eval,Bin.eval,v,q]
  change NativeBinary.view (rows 0 m (family.rows v)) (output.eval v) p = _
  rw [loc]
  refine hit.trans (congrArg (NativeBinary.encode p) ?_)
  have right := congrFun (congrFun (power_value degree) x) y
  cases x <;> cases y <;> simpa [PermissionTransferFourRows.at_, PermissionTransferCompute.view] using congrArg (fun z : Int => (z : FinitePrecision.Word p)) right

theorem matrix_literals {A : Type u} (src : A→List Bool) (p degree : A→Nat) (x y : A→Bool)
    (head : ∀i, Prints src (fun j=>tally (params (p j) (degree j) (x j) (y j) i))) :
    Prints src (fun j=>NativeBinary.encode (p j)
      (((PermissionUniversalPath.mat^(degree j)) (x j) (y j) : Int) : FinitePrecision.Word (p j))) := by
  obtain ⟨D,o,F,C,e,clock,run⟩ := PermissionExposedSliceFile.ordinary family (by decide:4≤252) output w
  let q := fun j=>RawFamily.binarySource (by decide:4≤252) (params (p j) (degree j) (x j) (y j)) []
  have prepared : Prints src (fun j=>Fields.bits (q j)) :=
    frame src (by decide:4≤252) (fun j=>params (p j) (degree j) (x j) (y j)) (fun _=>[]) head (constant src [])
  apply prepared.raw clock
  intro j
  exact (run (params (p j) (degree j) (x j) (y j)) []).trans
    (read_entry (p j) (degree j) (x j) (y j) (NativeBinary.memory []))

#print axioms power_value
#print axioms read_entry
#print axioms matrix_literals
end Paper7.DiagonalCompose.MatrixWord
