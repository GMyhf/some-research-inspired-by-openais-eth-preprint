import ActualPascal
import Paper7.NativeDfsLeafMaskFile

/-! Charge the exact prefix that removes slack positions from a decoded
support, including the empty invalid response after its marker is removed. -/
noncomputable section
namespace SharpETH.Compact.NativeWordPrefix
open Paper7 NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

structure Input where
  length : Nat
  bits : List Bool

def Input.src (a : Input) := pair (tally a.length) a.bits
def Input.out (a : Input) := a.bits.take a.length

structure Measured where
  a : Input
  bound : a.length≤a.bits.length

theorem exact_prefix : Prints (fun x : Measured=>x.a.src) (fun x=>x.a.out) := by
  let act := (second source).take index |>.copy_
  apply primitive _ _ (tagged source act)
  intro x
  let data := x.a.src
  let n := data.length
  have parts := pair_within (original data) (n+1) (n+1)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) act
  apply parts.1.trans
  let v := extend (fun _ : Fin 1=>n) (tally x.a.length).length
  have left := parts.2.1
  have right := parts.2.2
  have exact_ : index.eval v=(x.a.bits.take x.a.length).length := by
    rw [index_value,List.length_take,tally,List.length_replicate,min_eq_left x.bound]
  have same : x.a.bits.take x.a.length++x.a.bits.drop x.a.length=x.a.bits :=
    List.take_append_drop ..
  have input : Has (second source) v (memory data) n
    (x.a.bits.take x.a.length++x.a.bits.drop x.a.length) := by
    rw [same]
    exact right
  have h := (input.split index exact_).1.raise (Nat.le_succ _)
  apply h.copied
  have space := h.room
  omega

theorem print_prefix : Prints Input.src Input.out := by
  let raw := copy Input.src
  let minlen := fun a : Input=>min a.bits.length a.length
  have needed : Prints Input.src (fun a=>tally (minlen a)) :=
    ActualPascal.smaller raw.second.length_ raw.first
  let target := fun a : Input=>Measured.mk ⟨minlen a,a.bits⟩ (min_le_left ..)
  apply ((needed.both raw.second).then_ (exact_prefix.reindex target)).congr
  intro a
  change a.bits.take (min a.bits.length a.length) = a.bits.take a.length
  by_cases h : a.length≤a.bits.length
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega)]
    calc
      _ = a.bits := List.take_of_length_le le_rfl
      _ = _ := (List.take_of_length_le (by omega)).symm

#print axioms exact_prefix
#print axioms print_prefix
end SharpETH.Compact.NativeWordPrefix
