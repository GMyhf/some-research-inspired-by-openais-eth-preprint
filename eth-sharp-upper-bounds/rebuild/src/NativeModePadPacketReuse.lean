import NativeModePadMeasure
import NativeModePadDescriptorCollector

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeBucket.Width.NativeModeMetadata
open NativeVertexIngress (payload)

abbrev padSite := graphSite Environment.padMeasure

theorem pad_measure_retained : Prints Environment.padMeasure (fun a=>tally a.d) := by
  have len : Prints Environment.padMeasure (fun a=>true::tally a.d) := by
    apply (copy Environment.padMeasure).second.first.second.congr
    intro a
    simp [tally,List.replicate_succ]
  exact len.then_ (dropOne (fun _ : Environment => true) (fun a => tally a.d))

def oldPaddedOrdinal (right : Bool) (s : Environment × Nat) :=
  if right then s.2-s.1.d else s.2

/-- Original packet machine on the old vertex number. The original
right ordinal is computed by subtracting the measured pad count. -/
theorem actual_original_packet_in_padded_order (right : Bool) :
    Computes padSite (fun s=>payload s.1.graph s.1.table (oldPaddedOrdinal right s)) := by
  let r := copy padSite
  have oldPrefix : Prints padSite (fun s=>s.1.shadow.initial) :=
    r.first.second.then_ (shadow_prepared.reindex Prod.fst)
  have num : Prints padSite (fun s=>tally (oldPaddedOrdinal right s)) := by
    cases right with
    | false => exact r.second
    | true =>
        let n := r.first.then_ (pad_measure_retained.reindex Prod.fst)
        apply ((r.second.both n).then_
          (difference (fun s : Environment × Nat => tally s.2)
            (fun s=>tally s.1.d))).congr
        intro s
        simp [oldPaddedOrdinal,tally]
  exact ((oldPrefix.both num).computes.then_ (actual_mode_packet.reindex
    (fun s : Environment × Nat => (s.1.shadow,oldPaddedOrdinal right s)))).congr
    (fun _=>rfl)

theorem old_payload_at_left (a : Environment) (j : Nat) (h : j<a.m.a.J) :
    payload a.graph a.table j = (a.leftPacket ⟨j,h⟩).bytes := by
  unfold payload
  change (if w : j<a.m.a.J+a.m.a.J then (a.table ⟨j,w⟩).bytes else []) = _
  have h' : j<a.m.a.J+a.m.a.J := by omega
  rw [dif_pos h', ←true_index_left a j h,Environment.table,Fin.addCases_left]
  apply congrArg (fun v : Fin a.m.a.J => (a.leftPacket v).bytes)
  apply Fin.ext
  change min (a.m.a.J-1) j = j
  exact min_eq_right (by omega)

theorem old_payload_at_right (a : Environment) (j : Nat)
    (lo : a.m.a.J≤j) (hi : j<a.m.a.J+a.m.a.J) :
    payload a.graph a.table j = (a.rightPacket ⟨j-a.m.a.J,by omega⟩).bytes := by
  unfold payload
  change (if w : j<a.m.a.J+a.m.a.J then (a.table ⟨j,w⟩).bytes else []) = _
  rw [dif_pos hi, ←true_index_right a j lo hi, Environment.table,Fin.addCases_right]
  apply congrArg (fun v : Fin a.m.a.J => (a.rightPacket v).bytes)
  apply Fin.ext
  change min (a.m.a.J-1) (j-a.m.a.J) = j-a.m.a.J
  exact min_eq_right (by omega)

#print axioms old_payload_at_left
#print axioms old_payload_at_right
#print axioms pad_measure_retained
#print axioms actual_original_packet_in_padded_order
end SharpETH.Compact.NeutralPadding
