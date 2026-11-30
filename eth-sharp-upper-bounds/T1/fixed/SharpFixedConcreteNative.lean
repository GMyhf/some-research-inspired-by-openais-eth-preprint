import SharpFixedConcreteGuard
import SharpFixedNativeIncidence

/- Native CP74 composition of proved concrete finite guards, staged pending
the pinned native import closure. -/
noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 Paper7.NativeDfsActive Paper7.NativeDfsActive.History
open Concrete NativeIncidence Incidence

variable {n : ℕ} {F : Formula (Fin n)}

def input (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n) :
    NativeIncidence.Input (L:=(emittedRows cs).length) (R:=(inventory cs).length) (n:=n) :=
  ⟨actualRows cs hd hc,by omega⟩

theorem exact_edge_extent (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n) :
    edges (input cs hd hc hn)=2*Fintype.card (Wire F)+n := by
  rw [edges,show (input cs hd hc hn).live=actualRows cs hd hc from rfl,
    actual_packed_length cs hd hc]

theorem concrete_arity_guard (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (k : ℕ) (hk : ∀ C : F, C.val.card≤k) :
    let q := input cs hd hc hn
    ∀ i : Fin (((emittedRows cs).length+n)+((inventory cs).length+n)),
      arity (leftEnd q) (rightEnd q) i.val ≤ max k 3 := by
  intro q i
  let x:=leftEnd q
  let y:=rightEnd q
  let a : Fin (edges q)→Bool := fun _=>false
  have hx (i : Fin ((emittedRows cs).length+n)) :
      (localWord x i a).length ≤ max k 3 :=
    physical_guard_left cs hd hc k hk i a
  have hy (i : Fin ((inventory cs).length+n)) :
      (localWord y i a).length ≤ max k 3 := by
    rw [show y=physicalRight cs hd hc from rfl,physical_guard_right]
    split <;> omega
  refine Fin.addCases (fun v=>?_) (fun j=>?_) i
  · rw [Fin.coe_castAdd,left_arity]
    simpa only [localWord,List.length_map,NativePhysicalSlots.slots,
      NativeDfsNetwork.PortWords.incidents] using hx v
  · rw [Fin.coe_natAdd,right_arity]
    simpa only [localWord,List.length_map,NativePhysicalSlots.slots,
      NativeDfsNetwork.PortWords.incidents] using hy j

theorem fiber_arity {M K : ℕ} (f : Fin M → Fin K) (v : Fin K) :
    Fintype.card {e : Fin M // f e=v} =
      (NativePhysicalSlots.slots (NativeDfsNetwork.PortWords.incidents f v)).length := by
  let fwd := NativeDfsNetwork.PortWords.edgeAt f v
  let bij := Equiv.ofBijective fwd
    ⟨(NativeDfsNetwork.PortWords.edge_strict f v).injective,
      NativeDfsNetwork.PortWords.edge_onto f v⟩
  simpa only [Fintype.card_fin] using (Fintype.card_congr bij).symm

theorem concrete_maximum_guard (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (k : ℕ) (hk : ∀ C : F, C.val.card≤k) (desc : List Bool) :
    maximum (graph (input cs hd hc hn) desc) ≤ max k 3 := by
  let q := input cs hd hc hn
  have h := concrete_arity_guard cs hd hc hn k hk
  change max (peak (leftEnd q)) (peak (rightEnd q)) ≤ _
  apply max_le
  · unfold peak
    apply Finset.sup_le
    intro v _
    rw [fiber_arity,←left_arity (leftEnd q) (rightEnd q)]
    exact h (Fin.castAdd _ v)
  · unfold peak
    apply Finset.sup_le
    intro v _
    rw [fiber_arity,←right_arity (leftEnd q) (rightEnd q)]
    exact h (Fin.natAdd _ v)

#print axioms exact_edge_extent
#print axioms concrete_arity_guard
#print axioms fiber_arity
#print axioms concrete_maximum_guard
end SharpETH.Fixed.ConcreteNative





