import MonomialRestriction
import SourcePortOrder
import NativeSharpAdapter

/-! Physical stable filter that extracts one block's little-endian word
from the full native vertex-port state using the aligned static labels.
It works for noncontiguous block positions without sorting at query time. -/
noncomputable section
namespace SharpETH.Compact.NativePortFilter
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

structure Job where
  width : Nat
  flags : Fin width→Bool
  bits : Fin width→Bool

def Job.source (j : Job) := pair (List.ofFn j.flags) (List.ofFn j.bits)
def Job.out (j : Job) := (slots j.flags).map j.bits

def code (a b : Span k) : Plan k :=
  MonomialRestriction.project a.size a.start b.start

theorem prints : Prints Job.source Job.out := by
  apply primitive _ _ (tagged source (code (first source) (second source)))
  intro j
  let x:=j.source
  let n:=x.length
  have parts:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (code (first source) (second source))
  apply parts.1.trans
  have left := parts.2.1.raise (Nat.le_succ _)
  have right := parts.2.2.raise (Nat.le_succ _)
  have a := left.length_.trans List.length_ofFn
  have al := left.room
  have bl := right.room
  rw [List.length_ofFn] at al bl
  refine MonomialRestriction.projected _ _ _ _ _ _ _ _ _ _ a
    (by omega) ?_ ?_ ?_ ?_
  · simpa only [List.length_ofFn] using al
  · simpa only [List.length_ofFn] using bl
  · simpa only [List.length_ofFn] using left.view_
  · simpa only [List.length_ofFn] using right.view_

/-- Reindex by the actual increasing native edge IDs, not by a newly
chosen order. Both flags and received bits stay aligned. -/
def jobFor {A : Type} (ids : List A) (wanted bits : A→Bool) : Job :=
  ⟨ids.length,(fun i=>wanted (ids.get i)),(fun i=>bits (ids.get i))⟩

theorem raw_job {A : Type} (ids : List A) (wanted bits : A→Bool) :
    (jobFor ids wanted bits).source = pair (ids.map wanted) (ids.map bits) := by
  simp only [Job.source,jobFor,List.ofFn_eq_map]
  change pair ((List.finRange ids.length).map (wanted ∘ ids.get))
    ((List.finRange ids.length).map (bits ∘ ids.get)) = _
  rw [←List.map_map,←List.map_map,List.finRange_map_get]

theorem selected_job {A : Type} (ids : List A) (wanted bits : A→Bool) :
    (jobFor ids wanted bits).out = (ids.filter wanted).map bits := by
  simp only [Job.out,jobFor,slots]
  change ((List.finRange ids.length).filter (wanted ∘ ids.get)).map (bits ∘ ids.get) = _
  rw [←List.map_map,←List.filter_map,List.finRange_map_get]

structure LeftPair where
  E : Nat
  G : Nat
  H : Nat
  l : Fin E→Fin G
  r : Fin E→Fin H
  g : Fin G
  h : Fin H
  mask : Fin E→Bool

def LeftPair.selector (j : LeftPair) := (portIds j.l j.g).map (fun e=>decide (j.r e=j.h))
def LeftPair.source (j : LeftPair) := pair j.selector (sourceBits j.l j.g j.mask)
def LeftPair.out (j : LeftPair) := pairBits j.l j.r j.g j.h j.mask
def LeftPair.f (j : LeftPair) := jobFor (portIds j.l j.g) (fun e=>decide (j.r e=j.h)) j.mask

theorem native_left_pair : Prints LeftPair.source LeftPair.out := by
  have src : LeftPair.source = Job.source ∘ LeftPair.f := by
    funext j
    exact (raw_job _ _ _).symm
  rw [src]
  apply (prints.reindex LeftPair.f).congr
  intro j
  change j.f.out = _
  rw [LeftPair.f,selected_job]
  unfold LeftPair.out
  simp only [portIds,pairBits,pairIds,List.filter_filter,Bool.and_comm]

def LeftPair.swap (j : LeftPair) : LeftPair :=
  ⟨j.E,j.H,j.G,j.r,j.l,j.h,j.g,j.mask⟩

def LeftPair.leftActual (j : LeftPair) := pair j.selector
  (NativeDfsNetwork.PortWords.word j.l j.g j.mask)
def LeftPair.rightActual (j : LeftPair) := pair j.swap.selector
  (NativeDfsNetwork.PortWords.word j.r j.h j.mask)

theorem actual_left : Prints LeftPair.leftActual LeftPair.out := by
  have e : LeftPair.leftActual=LeftPair.source := by
    funext j
    change pair j.selector (NativeDfsNetwork.PortWords.word j.l j.g j.mask) = _
    rw [native_sourceBits]
    rfl
  rw [e]
  exact native_left_pair

theorem actual_right : Prints LeftPair.rightActual LeftPair.out := by
  apply (actual_left.reindex LeftPair.swap).congr
  intro j
  change pairBits j.r j.l j.h j.g j.mask=pairBits j.l j.r j.g j.h j.mask
  simp only [pairBits,pairIds,Bool.and_comm (decide (j.r _ = j.h))]

#print axioms actual_left
#print axioms actual_right
#print axioms raw_job
#print axioms selected_job
#print axioms native_left_pair
#print axioms prints
end SharpETH.Compact.NativePortFilter
