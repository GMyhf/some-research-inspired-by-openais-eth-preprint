import Paper7.GlobalParityPermissionOffsets

/-! A single ordinary transducer reads an original width-three formula and
writes the actual polarity of every immutable permission in its padded
loopless host. The bottom bit is the original model parity. -/
noncomputable section
namespace Paper7.GlobalParityOriginalPermissionFile
open DefinitionalCNF PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
open GlobalParityHamiltonianHard GlobalParityHamiltonianSource GlobalParityHamiltonianPermission
open PermanentEncoding HCSwitch OrdinaryPermissions HCPermissions
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open scoped Classical
abbrev raw (I:Instance):= (GlobalParityCountedGraphFile.normalized I).f
abbrev d (I:Instance):=GlobalParitySourceMatrix.dim (raw I)
abbrev D (I:Instance):=GlobalParityPaddedCount.N (d I)
abbrev K (I:Instance):=PhysicalCells.printedK (D I)
def edges (I:Instance):Fin (d I)→Fin (d I)→Bool:=host (table (raw I))
theorem nonempty_ (I:Instance):0<d I:=by unfold d GlobalParitySourceMatrix.dim N;omega
def root (I:Instance):Fin (D I):=⟨0,(nonempty_ I).trans_le (Nat.le_add_right ..)⟩
def copy (I:Instance):Fin (K I):=⟨0,PrintedWidths.positive_copies _⟩
def paint (I:Instance):P (K:=K I) (loopless (D I))→Bool:=
  bits (fun _=>true) (fun e j=>if j=copy I then gate (GlobalParityPaddedCount.result (edges I)) e else true)
abbrev core (I:Instance):=immutable (loopless (D I)) (root I) (paint I)
abbrev layout (I:Instance):=GlobalParityPermissionAddress.geometry (loopless (D I)) (root I) (paint I)
def physical (I:Instance):Input:=Fields.word (GlobalParityPaddedFile.file (GlobalParitySourceMatrix.bit (raw I)))
theorem contiguous (I:Instance):
    GlobalParityCountedGraphFile.file I=GlobalParitySquareSource.input (d I) (GlobalParitySourceMatrix.bit (raw I)):=by
  exact Fields.word_bits (GlobalParitySquareSource.input (d I) (GlobalParitySourceMatrix.bit (raw I)))
theorem agrees (I:Instance):GlobalParityPaddedFile.graph (GlobalParitySourceMatrix.bit (raw I))=edges I:=by
  funext i j;unfold GlobalParityPaddedFile.graph GlobalParityPaddedFile.addr GlobalParitySourceMatrix.bit
  rw [Equiv.symm_apply_apply];rfl
theorem signs (I:Instance) (p:P (K:=K I) (loopless (D I))):
    (Fields.bits (physical I))[GlobalParityPermissionOffsets.offset p]?=some (paint I p):=by
  rw [physical,Fields.bits_word,GlobalParityPaddedFile.file,agrees,←(GlobalParityPrintedPadding.parameters (d I)).2.2.2,
    ←GlobalParityPaddedCount.original_K]
  exact GlobalParityPermissionOffsets.actual _ (PrintedWidths.positive_copies _) p
theorem counted (I:Instance):Nat.card (model (core I))=Nat.card {x//Holds I.f x}:=by
  exact (GlobalParityPaddedCount.fixed (edges I) (nonempty_ I) (closedDiag _)).trans
    ((Nat.card_congr (selections (edges I))).symm.trans (GlobalParityCountedGraphFile.counted I))
theorem physical_map:Computed explicitSource physical ∧ Computed (fun J:{I:Instance//I.Bounded}=>J.val.source) (fun J=>physical J.val):=by
  obtain ⟨M,o,f,C,e,run_,ok⟩:=GlobalParityPaddedFile.ordinary
  have next:∀I:Instance,f (GlobalParityCountedGraphFile.file I)=physical I:=by
    intro I;rw [contiguous];exact ok _ (nonempty_ I) _
  exact ⟨compose GlobalParityCountedGraphFile.source.1 (from_total _ _ M o f C e run_ next),
    compose GlobalParityCountedGraphFile.source.2 (from_total _ _ M o f C e run_ (fun J=>next J.val))⟩
theorem lowest (I:Instance) (pol:ExposureSeats.Units (layout I).slot→Bool) (depth p H dt:ℕ):
    (GlobalParityNativeAddress.word (core I) (layout I) pol depth
      (PermissionExposedRun.precision (core I) p H dt-1)).val%2=Nat.card {x//Holds I.f x}%2:=by
  rw [GlobalParityNativeAddress.original];exact congrArg (·%2) (counted I)
#print axioms physical_map
#print axioms signs
#print axioms lowest
end Paper7.GlobalParityOriginalPermissionFile
end
