import NativeModePadPacketReuse
import NativeModePadDescriptorRouter
import NativeModePadFrameAssembly
import NativeModePadGeometryFromSource
import T2UniformResourcePadPacket
import T2LeftNeutralPadRetained

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeBucket.Width.NativeModeMetadata
open NativeVertexIngress (payload book_for)

private def actualPad (a : Environment) : Padded := ⟨a,a.d⟩

theorem native_padded_payload :
    Computes padSite (fun s=>payload (actualPad s.1).graph (actualPad s.1).table s.2) := by
  let r := copy padSite
  let l := fun s : Environment × Nat => (neutralLeftPacket s.1.p s.1.d).bytes
  let u := fun s : Environment × Nat => (neutralRightPacket s.1.p (s.1.d+1)).bytes
  let L : Computes padSite l := (r.first.second.then_
    (actual_neutral_left_packet.reindex Prod.fst)).computes
  let R : Computes padSite u := (r.first.second.then_
    (actual_neutral_right_packet.reindex Prod.fst)).computes
  let route := actual_four_region_descriptor_route Environment.padMeasure
    (fun a=>a.m.a.J) (fun a=>a.d) pad_measure_group pad_measure_retained
    _ l _ u (actual_original_packet_in_padded_order false) L
      (actual_original_packet_in_padded_order true) R
  apply route.congr
  rintro ⟨a,j⟩
  let p := a.d
  let J := a.m.a.J
  have e : (actualPad a).table =
      extendedPacketTable J p a.leftPacket a.rightPacket
        (neutralLeftPacket a.p a.d) (neutralRightPacket a.p (a.d+1)) := rfl
  change (if j<J then payload a.graph a.table j
    else if j<J+p then (neutralLeftPacket a.p a.d).bytes
    else if j<J+p+J then payload a.graph a.table (j-p)
    else if j<J+p+(J+p) then (neutralRightPacket a.p (a.d+1)).bytes
    else []) = _
  have encoded : payload (actualPad a).graph (actualPad a).table j =
      routedPacketBytes J p a.leftPacket a.rightPacket
        (neutralLeftPacket a.p a.d) (neutralRightPacket a.p (a.d+1)) j := by
    unfold payload
    rw [e]
    exact (routed_packet_bytes J p a.leftPacket a.rightPacket
      (neutralLeftPacket a.p a.d) (neutralRightPacket a.p (a.d+1)) j).symm
  rw [encoded]
  unfold routedPacketBytes
  by_cases h : j<J
  · rw [if_pos h,dif_pos h,old_payload_at_left a j h]
  · rw [if_neg h,dif_neg h]
    by_cases h' : j<J+p
    · rw [if_pos h',dif_pos h']
    · rw [if_neg h',dif_neg h']
      by_cases h'' : j<J+p+J
      · have hi : j-p<a.m.a.J+a.m.a.J := by dsimp [J] at h''; omega
        have lo : a.m.a.J≤j-p := by dsimp [J] at h'; omega
        rw [if_pos h'',dif_pos h'',old_payload_at_right a (j-p) lo hi]
        apply congrArg (fun v : Fin a.m.a.J => (a.rightPacket v).bytes)
        apply Fin.ext
        change j-p-a.m.a.J=j-(J+p)
        dsimp [J]
        omega
      · rw [if_neg h'',dif_neg h'']

theorem native_padded_descriptor :
    Computes Environment.padMeasure (fun a=>(actualPad a).descriptor) := by
  let src := Environment.padMeasure
  let e := copy src
  have dims := padded_archive_dimensions src actualPad pad_measure_group
    e.first pad_measure_retained
  have pos (a : Environment) : 0<(actualPad a).graph.V+(actualPad a).graph.H := by
    change 0<(a.m.a.J+a.d)+(a.m.a.J+a.d)
    have := a.m.a.pos
    omega
  exact actual_graph_descriptor src (Padded.graph ∘ actualPad)
    (fun a=>(actualPad a).table) dims.second dims.first pos native_padded_payload

theorem actual_padded_mode_raw_frame :
    Computes RetainedPrecisionInput.source RetainedPrecisionInput.frame := by
  let f : RetainedPrecisionInput → Environment := RetainedPrecisionInput.a
  let src := Environment.padMeasure ∘ f
  let r := copy src
  let source := (actual_wire_header_for_padding.reindex f)
  have geo := r.second.computes.then_ (actual_five_source_padded_geometry.reindex
    (fun a : RetainedPrecisionInput => ⟨a.a,a.positive⟩))
  have out : Computes src RetainedPrecisionInput.frame :=
    padded_raw_from_printers src (fun x=>x.run.padded) (fun x=>x.run.raw) (fun _=>rfl)
      (pad_measure_group.reindex f) r.first (pad_measure_retained.reindex f)
      r.second.first.first r.second.first.second geo (native_padded_descriptor.reindex f)
  exact source.then_ out

#print axioms native_padded_payload
#print axioms native_padded_descriptor
#print axioms actual_padded_mode_raw_frame
end SharpETH.Compact.NeutralPadding
