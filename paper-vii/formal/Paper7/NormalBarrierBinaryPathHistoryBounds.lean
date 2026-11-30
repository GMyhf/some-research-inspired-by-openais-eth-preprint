import Paper7.NormalBarrierBinaryPathDegree
import Paper7.NativeDfsFrameEnvelope
/-! The physical root file itself meets Appendix D's incidence and
scale bounds when the old valence is a valid original degree bound
chosen at most the original edge count (with the constant-size case). -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open NativeDfsActive NativeDfsControl.Files BitPath StatePath

theorem old_scale (p:Job):max 3 p.a.graph.E≤max 3 (Links p.a*2):=by
  have h:p.a.graph.E≤Links p.a*2:=by unfold Links;omega
  exact max_le (Nat.le_max_left ..) (h.trans (Nat.le_max_right ..))

theorem bundle_scale (p:Job):3*Width p.a≤Links p.a*2:=by
  have count:2≤Blocks p.a+1:=Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have slots:=Nat.mul_le_mul_right (Width p.a) count
  change 3*Width p.a≤(p.a.graph.E+(p.a.width+(p.a.width+((Blocks p.a+1)*Width p.a))))*2
  omega

theorem root_bounds (p:Job) (desc:Word)
    (old:∀u,(ports p.q.host.endpt u).card≤p.a.graph.delta)
    (size:p.a.graph.delta≤max 3 p.a.graph.E):History.RootBounds (p.original desc) 1:=by
  let g:=p.original desc
  have upscale:g.delta≤NativePhysicalSlots.Packing.degree g.s g.delta:=Nat.le_max_left .. 
  have valence:g.delta≤g.s:=max_le (size.trans (old_scale p))
    ((bundle_scale p).trans (Nat.le_max_right 3 _))
  have positive:=bundle_pos p.a.width
  refine ⟨?_,valence,(by decide : 0<1),(by decide : 0<1),?_,?_,?_⟩
  · change 0<max p.a.graph.delta (3*bundleBits p.a.width)
    omega
  · change Links p.a*2≤1*(max 3 (Links p.a*2))
    simpa only [one_mul] using (Nat.le_max_right 3 (Links p.a*2))
  · intro u
    apply Nat.le_trans _ upscale
    simpa only [Fintype.card_subtype] using row_arity p desc old u
  · intro u
    apply Nat.le_trans _ upscale
    simpa only [Fintype.card_subtype] using col_arity p desc u
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.root_bounds
