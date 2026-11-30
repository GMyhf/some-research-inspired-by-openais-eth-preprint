import NativeRawMenu
import NativeTestProjection

/-! One real test-row monomial bank, compacted from complete aligned source
bitmasks, retaining increasing original slot order and a terminator per term.
The outer selector in a grouped descriptor is a different file. -/
namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files
open NativeBucket.Width.RawMenu (Plan collect frame)
open NativeHighTerm (mask)
open NativeSupportNormalize (records)

abbrev W := List Bool

structure Scope where
  n : Nat
  keep : Fin n → Bool

def Scope.raw (a : Scope) := List.ofFn a.keep
def Scope.slots (a : Scope) := NativePhysicalSlots.slots a.keep
abbrev Scope.small (a : Scope) := Fin a.slots.length
def Scope.compact (a : Scope) (t : Finset (Fin a.n)) : Finset a.small :=
  Finset.univ.filter (fun j=>a.slots.get j ∈ t)

theorem packed_eq (a : Scope) (t : Finset (Fin a.n)) :
    (NativePortFilter.Job.mk a.n a.keep (fun i=>decide (i∈t))).out =
      mask (a.compact t) := by
  apply List.ext_getElem
  · simp [NativePortFilter.Job.out,Scope.slots,mask]
  · intro j hi hj
    simp [NativePortFilter.Job.out,Scope.compact,Scope.slots,mask]

def Scope.term (a : Scope) (t : Finset (Fin a.n)) := mask (a.compact t)++[true]

def plan : Plan Scope where
  Elem a := Finset (Fin a.n)
  base := Scope.raw
  field _ := mask
  out := Scope.term
  default _ := ∅

theorem one_term : Computes plan.raw (fun u : Σ a,plan.Elem a=>plan.out u.1 u.2) := by
  let mk (a : Scope) (t : Finset (Fin a.n)) : NativePortFilter.Job :=
    ⟨a.n,a.keep,fun i=>decide (i∈t)⟩
  let j := fun u : Σ a,plan.Elem a => mk u.1 u.2
  have p : Prints plan.raw (fun u=>mask (u.1.compact u.2)) := 
    (NativePortFilter.prints.reindex j).congr (fun u=>packed_eq u.1 u.2)
  exact (p.append (constant plan.raw [true])).computes

theorem default_term : Prints plan.base (fun a=>plan.field a (plan.default a)) := by
  apply (substitute Scope.raw (fun _=>[false])).congr
  intro a
  simp [Scope.raw,plan,mask,←List.map_eq_flatMap]

def bank (a : Scope) (ts : List (Finset (Fin a.n))) :=
  (MonomialScan.query (ts.map a.compact) ∅).bank

theorem bank_bytes (a : Scope) (ts : List (Finset (Fin a.n))) :
    bank a ts=ts.flatMap a.term := by
  unfold bank NativeDfsControl.Archive.Query.bank NativeMoment.blocks
  change ((List.range (ts.map a.compact).length).flatMap _) = _
  rw [List.length_map,←List.map_coe_finRange,List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get ts,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [MonomialScan.query,NativeDfsControl.Archive.Query.row,
    Scope.term,mask,i.isLt]

theorem measured_bank : Computes
    (fun u : Σ a : Scope,List (Finset (Fin a.n))=>pair u.1.raw (records u.2))
    (fun u=>bank u.1 u.2) := by
  apply ((collect plan default_term one_term).reindex
    (fun u : Σ a : Scope,List (Finset (Fin a.n)) =>
      NativeBucket.Width.RawMenu.Job.mk (p:=plan) u.1 u.2)).congr
  intro u
  exact (bank_bytes _ _).symm

#print axioms packed_eq
#print axioms one_term
#print axioms default_term
#print axioms bank_bytes
#print axioms measured_bank
end SharpETH.Compact.NativeDescriptorMonomials