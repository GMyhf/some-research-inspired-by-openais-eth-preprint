import Paper7.NativeDfsPortWords
import Paper7.NativeDfsRootFrame
import Paper7.OrdinaryMenuSlotSpins

/-! Native ports for the chronological collapsed layout.  Each occurrence
is physically emitted as two consecutive wires, the variable wire first
and the clause wire second. An isolated scale has no incident wires. -/
namespace Paper7.DiagonalCompose.ChronologicalPorts

open NativePhysicalSlots NativeDfsNetwork.PortWords
open OrdinaryMenuProbe.SlotSpins

def firstWire {m : Nat} (i : Fin m) : Fin (2*m) := ⟨2*i.val,by omega⟩
def secondWire {m : Nat} (i : Fin m) : Fin (2*m) := ⟨2*i.val+1,by omega⟩
def matrixVertex {m : Nat} (i : Fin m) : Fin (m+1) := ⟨i.val+1,by omega⟩
def col {m : Nat} (e : Fin (2*m)) : Fin (m+1) := ⟨e.val/2+1,by omega⟩

theorem slots_matrix {m : Nat} (i : Fin m) :
    slots (incidents col (matrixVertex i))=[firstWire i,secondWire i] := by
  have ls : List.Pairwise (fun a b : Fin (2*m)=>a<b)
      (slots (incidents col (matrixVertex i))) :=
    (List.pairwise_lt_finRange (2*m)).filter _
  have rs : List.Pairwise (fun a b : Fin (2*m)=>a<b) [firstWire i,secondWire i] := by
    simp [firstWire,secondWire]
  apply List.Sorted.eq_of_mem_iff ls rs
  intro e
  rw [member, List.mem_cons, List.mem_singleton]
  simp only [incidents,decide_eq_true_eq,Fin.ext_iff,col,matrixVertex,firstWire,secondWire]
  omega

theorem matrix_ports {m : Nat} (i : Fin m) (s : Fin (2*m)→Bool) :
    word col (matrixVertex i) s=[s (firstWire i),s (secondWire i)] := by
  unfold word
  rw [slots_matrix]
  rfl

theorem isolated_ports {m : Nat} (s : Fin (2*m)→Bool) :
    word col (0:Fin (m+1)) s=[] := by
  have noWire : slots (incidents col (0:Fin (m+1)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have h := (member _ e).mp he
    simp only [incidents,decide_eq_true_eq,Fin.ext_iff,col,Fin.val_zero] at h
    omega
  unfold word
  rw [noWire]
  rfl

/-- A clause's chronological literal indices determine its actual signed
wire word. Each occurrence must appear exactly once in the supplied list;
the sortedness premise forbids swapping different signs. -/
theorem clause_ports {E V : Nat} (x : Fin E→Fin V) (v : Fin V)
    (ids : List (Fin E)) (incidence : ∀e,e∈ids ↔ x e=v)
    (sorted : List.Pairwise (fun a b : Fin E=>a<b) ids) (s : Fin E→Bool) :
    word x v s=ids.map s := by
  unfold word
  congr 1
  apply List.Sorted.eq_of_mem_iff ((List.pairwise_lt_finRange E).filter _) sorted
  intro e
  change e ∈ slots (incidents x v) ↔ e ∈ ids
  rw [member,incidence]
  simp only [incidents,decide_eq_true_eq]

theorem matrix_ordered_spins {m : Nat} (i : Fin m) (s : Fin (2*m)→Bool) :
    spin (word col (matrixVertex i) s) 0=s (firstWire i) ∧
      spin (word col (matrixVertex i) s) 1=s (secondWire i) := by
  rw [matrix_ports]
  exact ⟨rfl,rfl⟩

#print axioms slots_matrix
#print axioms matrix_ports
#print axioms isolated_ports
#print axioms clause_ports
#print axioms matrix_ordered_spins
end Paper7.DiagonalCompose.ChronologicalPorts
