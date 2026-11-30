import Paper7.NativeBinaryAddTemplate
import Paper7.NativeDfsLeafMaskFile

namespace ETHSharpOuter.SparseDfs
open Paper7
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

structure Addition where
  width : ℕ
  old : ℕ
  leaf : ℕ

def Addition.input (p : Addition) := pair (mask p.width p.old) (mask p.width p.leaf)
def Addition.words (p : Addition) := mask p.width p.old ++ mask p.width p.leaf

private def w : Term 1 := .var 0
private def z : Term 1 := .constant 0
private def two : Term 1 := w.plus w
private def three : Term 1 := two.plus w
private def kernel : Family 1 := addTemplate w z w two three false

theorem sum_bits (p : Addition) :
    let v := fun _ : Fin 1=>p.width
    let M := memory p.words
    view (rows 0 M (kernel.rows v)) (two.eval v) p.width = mask p.width ((p.old+p.leaf)%2^p.width) := by
  let v := fun _ : Fin 1=>p.width
  let M := memory p.words
  obtain ⟨L,R⟩ := view_split M 0 (mask p.width p.old) (mask p.width p.leaf) (memory_view p.words)
  have eL : view M 0 p.width = mask p.width p.old := by simpa only [size] using L
  have eR : view M p.width p.width = mask p.width p.leaf := by simpa only [size,Nat.zero_add] using R
  change view (rows 0 M ((addTemplate w z w two three false).rows v)) (two.eval v) p.width = _
  rw [add_template]
  change view (rows 0 M (addRows p.width 0 p.width (p.width+p.width) (p.width+p.width+p.width) false))
    (p.width+p.width) p.width = _
  have h := add_value p.width 0 p.width (p.width+p.width) (p.width+p.width+p.width)
    p.old p.leaf M false (by omega) le_rfl le_rfl eL eR
  unfold Paper7.NativeDfsLeaf.MaskFile.mask
  rw [low_mod]
  simpa [BitStream.digit] using h

/-- Physical modular accumulator, one word of measured width and no
enumeration of modulus or count values. -/
theorem modular_add : Prints Addition.input (fun p => mask p.width ((p.old+p.leaf)%2^p.width)) := by
  let v := fun p : Addition => fun _ : Fin 1=>p.width
  have l : Prints Addition.input (fun p => mask p.width p.old) := fst_ _ _
  have width : Prints Addition.input (fun p=>tally p.width) :=
    l.length_.congr (fun p=>congrArg tally (size p.width p.old))
  have data : Prints Addition.input Addition.words := joined _ _
  have prep := frame Addition.input (by decide : 1≤252) v Addition.words (fun _=>width) data
  obtain ⟨D,o,f,C,e,clock,out⟩ := PermissionExposedSliceFile.ordinary kernel (by decide : 1≤252) two w
  exact prep.raw clock (fun p=>(out (v p) p.words).trans (sum_bits p))

#print axioms modular_add
end ETHSharpOuter.SparseDfs

