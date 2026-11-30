import Paper7.NativeDfsExtensionLeafOps
import Paper7.NativeBarrierProbeInput
import Paper7.NativePacketPublicData

/-! The actual ordinal is read in unary from the original depth-first loop.
A single operand at this ordinal is constructed in the chosen field. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativePacketPublicSource NativeBarrierProbeInput
open PermissionJetRingRegisters PermissionCompanionPolynomial NativeWordJet
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

structure Probe where
  use : Use
  i : ℕ
  fits : i<2^use.field.e

def Probe.file (v : Probe) := Files.pair v.use.source (tally v.i)
def Probe.params (v : Probe) := NativeBarrierProbeInput.params v.use.w 1 v.use.field.n 0 0 0 v.i
def Probe.before (v : Probe) := data v.use.field.toProfile (0 : Leaf.Cell v.use)++modulus v.use.field v.use.w
def Probe.node (v : Probe) := NativeDfsProbe.node v.use.field.f v.use.field.e v.use.w 1 v.i
def Probe.arg (v : Probe) := (equiv (AdjoinRoot v.use.field.f) v.use.w 1).symm v.node
def Probe.payload (v : Probe) := payloadFile v.use.field.f v.use.field.monic v.use.field.deg v.arg

theorem probe_bytes : Prints Probe.file Probe.payload := by
  let src := Probe.file
  have hdr : Prints src (Use.source ∘ Probe.use) := (copy src).first
  have fields (j : Fin 7) : Prints src (fun a=>tally (a.params j)) := by
    fin_cases j
    · exact hdr.first
    · exact constant _ (tally 1)
    · exact hdr.then_ (field_count.reindex Probe.use)
    · exact constant _ []
    · exact constant _ []
    · exact constant _ []
    · exact (copy src).second
  have x : Prints src (fun v=>data v.use.field.toProfile (0 : Leaf.Cell v.use)) :=
    hdr.then_ ((Leaf.constant_register false).reindex Probe.use)
  have input : Prints src Probe.before := x.append (hdr.then_ (modulus_file.reindex Probe.use))
  have req := frame src (by decide:7≤252) Probe.params Probe.before fields input
  obtain ⟨D,o,F,A,e,clk,go⟩ := NativeBarrierProbeInput.ordinary
  apply req.raw clk
  intro v
  let p := v.use.field
  have got := go v.use.w 1 p.n 0 0 0 v.i p.f p.monic p.deg [] rfl v.fits
  apply got.trans
  change PermissionJetInverseSource.file 1 (array p.f p.monic p.deg v.node) _ =
    PermissionJetInverseSource.file 1 (array p.f p.monic p.deg ((equiv (AdjoinRoot p.f) v.use.w 1) v.arg)) _
  rw [Probe.arg,RingEquiv.apply_symm_apply]

end Paper7.NativeDfsExtension
