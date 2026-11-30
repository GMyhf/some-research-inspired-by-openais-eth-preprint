import Paper7.NativeBinaryCompareTemplate
import Paper7.NativeDfsLeafMaskFile

namespace ETHSharpOuter.PhysicalGreedy
open Paper7
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open Paper7.WordSimulation.MultiTape Interpreter
open Flat

structure CompareInput where
  width : ℕ
  x : ℕ
  y : ℕ
  xfit : x < 2^width
  yfit : y < 2^width

def CompareInput.source (a : CompareInput) :=
  pair (mask a.width a.x) (mask a.width a.y)

def CompareInput.payload (a : CompareInput) :=
  mask a.width a.x ++ mask a.width a.y

private def w : Term 1 := .var 0
private def z : Term 1 := .constant 0
private def d : Term 1 := w.plus w

theorem compare_value (a : CompareInput) :
    let v := fun _ : Fin 1 => a.width
    let M := memory a.payload
    view (rows 0 M ((lessTemplate w z w d).rows v)) (d.eval v) 1 = [decide (a.x<a.y)] := by
  let v := fun _ : Fin 1 => a.width
  let M := memory a.payload
  obtain ⟨L,R⟩ := view_split M 0 (mask a.width a.x) (mask a.width a.y) (memory_view a.payload)
  have eL : view M 0 a.width = mask a.width a.x := by simpa only [size] using L
  have eR : view M a.width a.width = mask a.width a.y := by simpa only [size,Nat.zero_add] using R
  change view (rows 0 M ((lessTemplate w z w d).rows v)) (d.eval v) 1 = _
  rw [less_template]
  change view (rows 0 M (lessRows a.width 0 a.width (a.width+a.width))) (a.width+a.width) 1 = _
  change (rows 0 M (lessRows a.width 0 a.width (a.width+a.width)) ((a.width+a.width:ℕ):ℤ)) :: [] = _
  rw [less_value _ _ _ _ a.x a.y M (by omega) le_rfl a.xfit a.yfit eL eR]

/-- An actual CP74 finite-control machine tests bounded scored words in
polynomial time in their encoding width, without decoding the count in unary. -/
theorem binary_less :
    Prints CompareInput.source (fun a => [decide (a.x < a.y)]) := by
  let v := fun (a : CompareInput) (_ : Fin 1) => a.width
  have l : Prints CompareInput.source (fun a => mask a.width a.x) :=
    fst_ (fun a : CompareInput => mask a.width a.x) (fun a => mask a.width a.y)
  have payload : Prints CompareInput.source CompareInput.payload :=
    joined (fun a : CompareInput => mask a.width a.x) (fun a => mask a.width a.y)
  have width : Prints CompareInput.source (fun a => tally (a.width)) :=
    l.length_.congr (fun a => congrArg tally (size a.width a.x))
  have request := frame CompareInput.source (by decide : 1≤252) v CompareInput.payload (fun _ => width) payload
  obtain ⟨D,o,F,C,e,clock,out⟩ := Paper7.PermissionExposedSliceFile.ordinary
    (lessTemplate w z w d) (by decide : 1≤252) d (.constant 1)
  exact request.raw clock (fun a => (out (v a) a.payload).trans (compare_value a))

#print axioms binary_less
end ETHSharpOuter.PhysicalGreedy



