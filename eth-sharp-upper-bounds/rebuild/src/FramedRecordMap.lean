import NativeProducerAssembly
import FramedRecordCount
import RaggedRecordReader

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

/-- Reusable nonempty record-list map; counts the true records then invokes
the physical row transformation. This is not a materialized index oracle. -/
theorem map_framed_nonempty {I : Type} (ctx : I → Word) (ws : I → List Word)
    (ne : ∀ i, 0<(ws i).length) (f : I → Word → Word)
    (step : Computes (fun z : Σ i : I, Fin (ws i).length=>pair (ctx z.1) ((ws z.1).get z.2))
      (fun z=>f z.1 ((ws z.1).get z.2))) :
    Computes (fun i=>pair (ctx i) (serial (ws i))) (fun i=>serial ((ws i).map (f i))) := by
  let src : I → Word := fun i=>pair (ctx i) (serial (ws i))
  let p := copy src
  let J := Σ i : I, Fin (ws i).length
  let cbsource : J → Word := fun z=>pair (src z.1) (tally z.2.val)
  let q := copy cbsource
  have get := (q.first.second.both q.second).computes.then_
    (read_serial.reindex (fun z : J=>⟨ws z.1,z.2⟩))
  have new := (q.first.first.computes.both get).then_ step
  let gen : I → Nat → Word := fun i j=>if h:j<(ws i).length then pair (f i ((ws i).get ⟨j,h⟩)) [] else []
  have code : Computes cbsource (fun z=>gen z.1 z.2.val) := by
    apply (new.both (constant cbsource []).computes).congr
    rintro ⟨a,⟨j,h⟩⟩
    dsimp only [gen]
    rw [dif_pos h]
  have count := p.second.computes.then_ (count_framed_records.reindex ws)
  have loop := collect_rows src (fun i=>(ws i).length) gen ne code
  apply (p.computes.both count).then_ loop |>.congr
  intro a
  unfold NativeDfsBatch.collected serial SharpUpper.Canonical.serial
  simp only [List.flatMap_map]
  rw [←List.map_coe_finRange (ws a).length,List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get (ws a),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  dsimp only [gen]
  rw [dif_pos j.isLt]
  rfl

#print axioms map_framed_nonempty
end
end SharpETH.Fixed.Producer
