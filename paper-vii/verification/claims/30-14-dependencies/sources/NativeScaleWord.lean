import Paper7.AlgebraPermissionTransferWordPower
import Paper7.AlgebraPermissionTransferLiteral
import Paper7.AlgebraPermissionTransferReturnedWord
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeDfsFileArguments

/-! A native scalar multiplier power consumes a real width-p accumulator
and public unary exponent, generates the literal multiplier on tape, and
returns the updated complete width-p word. -/
noncomputable section
namespace Paper7.DiagonalCompose.ScaleWord
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Files

def w : Term 2 := .var 0
def exponent : Term 2 := .var 1
def unit : Term 2 := w.plus (.constant 1)
def factor : Term 2 := unit.plus w
def init : Term 2 := factor.plus w
def program (x : Int) : Family 2 :=
  .seq (.seq (.seq (PermissionTransferReturnedWord.seedT w w)
    (PermissionTransferLiteral.emit x w unit factor init))
    (copyTemplate w (.constant 0) init))
    (PermissionTransferWordPower.emit w init factor exponent)
def output : Term 2 := PermissionTransferWordPower.slotT w init exponent
def parameters (p e : Nat) : Fin 2→Nat := ![p,e]

theorem computed (p e : Nat) (x : Int) (y : FinitePrecision.Word p) (m : Int→Bool)
    (input : NativeBinary.view m 0 p=NativeBinary.encode p y) :
    let v := parameters p e
    NativeBinary.view (rows 0 m ((program x).rows v)) (output.eval v) p =
      NativeBinary.encode p (y*(x:FinitePrecision.Word p)^e) := by
  let one := p+1
  let f := one+p
  let st := f+p
  let a := rows 0 m (PermissionTransferReturnedWord.seed p p)
  let b := rows 0 a (PermissionTransferLiteral.code_ x p one f st)
  let c := rows 0 b (copyRows p 0 st)
  obtain ⟨oldA,constantA⟩ := PermissionTransferReturnedWord.ready p p m
  obtain ⟨oldB,valueB⟩ := PermissionTransferLiteral.value x p one f st a constantA (by dsimp [st,f];omega) le_rfl
  have oldB' (j : Nat) (hj : j<p) : b j=m j := by
    exact (oldB j (by dsimp [f,one];omega)).trans (oldA j hj)
  have source := (below_view m b p 0 p oldB' (by omega)).trans input
  have initial := (copy_value p 0 st b (.inl (by dsimp [st,f,one];omega))).trans source
  have oldC (j : Nat) (hj : j<st) : c j=b j := copy_other p 0 st j b (.inl hj)
  have constant := (below_view b c st f p oldC le_rfl).trans valueB
  have answer := (PermissionTransferWordPower.value p st f e c y (x:FinitePrecision.Word p) le_rfl initial constant).2
  simp only [program,Family.rows,PermissionTransferReturnedWord.seeded,PermissionTransferLiteral.printed,
    copy_template,PermissionTransferWordPower.printed,rows_append,output,PermissionTransferWordPower.slotT,
    w,exponent,unit,factor,init,Term.eval,Term.plus,Bin.eval,Term.times_value,parameters]
  exact answer

theorem scale_literals {A : Type u} (src : A→List Bool) (p e : A→Nat)
    (x : Int) (y : (j : A) → FinitePrecision.Word (p j))
    (width : Prints src (fun j=>tally (p j))) (exponents : Prints src (fun j=>tally (e j)))
    (init_ : Prints src (fun j=>NativeBinary.encode (p j) (y j))) :
    Prints src (fun j=>NativeBinary.encode (p j) (y j*(x:FinitePrecision.Word (p j))^(e j))) := by
  obtain ⟨D,o,F,C,d,clock,value⟩ := PermissionExposedSliceFile.ordinary (program x) (by decide:2≤252) output w
  let v := fun j=>parameters (p j) (e j)
  let xs := fun j=>NativeBinary.encode (p j) (y j)
  have params : ∀i,Prints src (fun j=>tally (v j i)) := by intro i;fin_cases i;exact width;exact exponents
  apply (frame src (by decide:2≤252) v xs params init_).raw clock
  intro j
  have size_ : (xs j).length=p j := NativeBinary.encode_length _
  have view_ : NativeBinary.view (memory (xs j)) 0 (p j)=xs j :=
    size_ ▸ memory_view (xs j)
  exact (value (v j) (xs j)).trans
    (computed (p j) (e j) x (y j) (memory (xs j)) view_)

theorem ordered_scale {A : Type u} (src : A→List Bool) (p k b e : A→Nat)
    (width : Prints src (fun j=>tally (p j)))
    (twos : Prints src (fun j=>tally (k j))) (threes : Prints src (fun j=>tally (b j)))
    (fives : Prints src (fun j=>tally (e j)))
    (start : Prints src (fun j=>NativeBinary.encode (p j) (1:FinitePrecision.Word (p j)))) :
    Prints src (fun j=>NativeBinary.encode (p j)
      ((2:FinitePrecision.Word (p j))^(k j)*(3:FinitePrecision.Word (p j))^(b j)*(5:FinitePrecision.Word (p j))^(e j))) := by
  let t := fun j=>((2:Int):FinitePrecision.Word (p j))
  let q := fun j=>((3:Int):FinitePrecision.Word (p j))
  let a := fun j=>(1:FinitePrecision.Word (p j))*t j^(k j)
  let c := fun j=>a j*q j^(b j)
  have a_ : Prints src (fun j=>NativeBinary.encode (p j) (a j)) :=
    scale_literals src p k 2 (fun j=>(1:FinitePrecision.Word (p j))) width twos start
  have c_ : Prints src (fun j=>NativeBinary.encode (p j) (c j)) :=
    scale_literals src p b 3 a width threes a_
  have d := scale_literals src p e 5 c width fives c_
  apply d.congr
  intro j
  simp only [t,q,a,c,Int.cast_ofNat,one_mul]

#print axioms computed
#print axioms scale_literals
#print axioms ordered_scale
end Paper7.DiagonalCompose.ScaleWord
