import NativeModePortOrder
import NativeBlockGroupWidth

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Base Slot indices wirePairs Wires left right sAt)
open NativeBlockGroup (Group)
open NativePortFilter (LeftPair)

structure Mode where
  a : Base
  d : Slot a → Nat
  legal : ∀ q,d q≤(sAt a d q).b.Ngh

def Mode.port (m : Mode) (q : Slot m.a) (x : Wires m.a m.d → Bool) : LeftPair :=
  ⟨(wirePairs m.a m.d).length,m.a.J,m.a.J,left m.a m.d,right m.a m.d,q.1,q.2,x⟩

def Mode.decoder (m : Mode) (q : Slot m.a) (x : Wires m.a m.d → Bool) :
    NativePackedPair.Job :=
  ⟨m.port q x,(sAt m.a m.d q).b.Ngh,m.d q,m.legal q,
    by simpa only [port,LeftPair.out,pairBits,List.length_map]
       using pair_count_physical m.a m.d q⟩

def Mode.groupList (m : Mode) (side : Bool) (g : Fin m.a.J) :=
  groupIndices m.a side g

theorem Mode.list_nonempty (m : Mode) (side : Bool) (g : Fin m.a.J) :
    (m.groupList side g).length≠0 := by
  have h : (g,g)∈m.groupList side g := by
    cases side <;> simp [Mode.groupList,groupIndices,indices,endpoint]
  intro e
  rw [List.length_eq_zero_iff.mp e] at h
  exact List.not_mem_nil h

def Mode.more (m : Mode) (side : Bool) (g : Fin m.a.J) :=
  (m.groupList side g).length-1

theorem Mode.more_fit (m : Mode) (side : Bool) (g : Fin m.a.J) :
    m.more side g+1=(m.groupList side g).length :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (m.list_nonempty side g))

def Mode.slot (m : Mode) (side : Bool) (g : Fin m.a.J) (i : Fin (m.more side g+1)) :=
  (m.groupList side g).get (Fin.cast (m.more_fit side g) i)

theorem Mode.group_count (m : Mode) (side : Bool) (g : Fin m.a.J) :
    m.more side g+1=m.a.J := by
  rw [m.more_fit]
  unfold Mode.groupList
  rw [group_indices_order,List.length_map,List.length_finRange]

theorem Mode.slot_home (m : Mode) (side : Bool) (g : Fin m.a.J) (i : Fin (m.more side g+1)) :
    endpoint side (m.slot side g i)=g := by
  have h : m.slot side g i∈m.groupList side g := List.get_mem ..
  exact of_decide_eq_true (List.mem_filter.mp h).2

def Mode.groupWord (m : Mode) (side : Bool) (g : Fin m.a.J) (x : Wires m.a m.d→Bool) :=
  NativeDfsNetwork.PortWords.word (fun e=>endpoint side ((wirePairs m.a m.d).get e)) g x

def Mode.group (m : Mode) (side : Bool) (g : Fin m.a.J) (x : Wires m.a m.d→Bool) :
    Group side where
  countMore := m.more side g
  raw := m.groupWord side g x
  block i := m.decoder (m.slot side g i) x
  width i := (sAt m.a m.d (m.slot side g i)).b.Ngh
  fit _ := Nat.le_refl _
  same i := by
    have hh := m.slot_home side g i
    cases side <;>
      simp only [Bool.false_eq_true,if_false,if_true,decoder,port,groupWord,LeftPair.leftActual,
        LeftPair.rightActual,endpoint] at hh ⊢ <;> (rw [hh]; try rfl)

theorem Mode.group_selector (m : Mode) (side : Bool) (g : Fin m.a.J)
    (x : Wires m.a m.d→Bool) (i : Fin (m.more side g+1)) :
    (m.group side g x).selector i =
      (widths m.a side (groupMode m.a m.d side g).requests).flatMap
        (NativeDescriptorMonomials.segment (endpoint (!side) (m.slot side g i)).val) := by
  rw [selector_physical m.a m.d side g (endpoint (!side) (m.slot side g i))]
  have hh := m.slot_home side g i
  cases side <;>
    simp only [Group.selector,Mode.group,decoder,port,LeftPair.swap,LeftPair.selector,endpoint,
      Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] at hh ⊢ <;>
      (rw [hh]; try rfl)

#print axioms Mode.decoder
#print axioms Mode.group
#print axioms Mode.group_selector
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



