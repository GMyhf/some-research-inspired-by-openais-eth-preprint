import NativeModePadRenderExact
import NativeModeUnadvised
import T2LeftNeutralPad

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeGraphTrial
open NativeBucket.Width.NativeModeMetadata

structure MeasuredPadInput where
  a : Environment
  pos : 0 < a.d

def MeasuredPadInput.source (x : MeasuredPadInput) := x.a.five_source

def MeasuredPadInput.pad (x : MeasuredPadInput) : Padded := ⟨x.a,x.a.d⟩

def MeasuredPadInput.job (x : MeasuredPadInput) : {p : PadMode // 0 < p.p} :=
  ⟨⟨x.a.d,x.a.m.a,x.a.m.d⟩,x.pos⟩

/-- The actual existing request bytes, not an advisor's old edge list,
are sufficient to print the geometry of the very same padded graph. -/
theorem actual_five_source_padded_geometry :
    Computes MeasuredPadInput.source
      (fun x=>rawEdges x.pad.graph.x x.pad.graph.y (fun _=>false) (fun _=>false)) := by
  let r := copy MeasuredPadInput.source
  have len : Prints MeasuredPadInput.source (fun x=>true::tally x.a.d) := by
    apply r.first.second.congr
    intro x
    simp [tally,List.replicate_succ]
  have q : Prints MeasuredPadInput.source (fun x=>x.job.val.raw) :=
    (len.then_ (dropOne (fun _ : MeasuredPadInput => true)
      (fun x => tally x.a.d))).both r.second
  apply (q.computes.then_ (actual_append_geometry.reindex MeasuredPadInput.job)).congr
  intro x
  exact (padded_native_exact_bytes x.job.val x.job.property).symm

#print axioms actual_five_source_padded_geometry
end SharpETH.Compact.NeutralPadding
