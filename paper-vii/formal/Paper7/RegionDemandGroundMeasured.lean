import Paper7.RegionDemandGroundPlayed
/-! Piecewise time and all-time workspace bounds for physical ground
messages, saved continuations and their computed successor replies. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Suspend (One Run)

theorem Driver.measured {ops:Fin n→Routine} {D:Decider} {d:Fin D.k} (m:Table ops) (region self:Fin n)
    (dr:Driver D d region self) (sel:ops self=dr.routine) (origin:Word) (a:Dialogue U) (value:Key U→Word)
    (M J T W B S F level:ℕ) (count:a.count≤J) (sizes:a.Extent M) (runs:a.Runs D d T W) (uses:a.Uses value):
    let L:=50*(n+origin.length+M+1);let P:=cost m.A m.e dr.A dr.e L
    L≤B→P+W≤S→(∀j (_hj:j+1<a.count),let mv:=Suspend.move origin a j
      Run m.routine B S F level (enter region mv.request) (value mv.op.key))→
    Run m.routine B S (J*((P+T)+P+F)) (level+1) (enter self (pair origin (began a.source))) a.reply:=by
  dsimp only;intro frame room child
  let L:=50*(n+origin.length+M+1);let P:=cost m.A m.e dr.A dr.e L
  have bytes:L≤B:=frame;have space_:P+W≤S:=room
  have both:1+m.A*(L+1)^m.e+dr.A*(L+1)^dr.e=P:=rfl
  have si:=self.isLt;have ri:=region.isLt
  have actions (j:ℕ) (live:j<a.count):let mv:=Suspend.move origin a j
      One m.routine B S (P+T) (enter self (pair origin (a.cur j))) (event region self mv):=by
    let mv:=Suspend.move origin a j
    have cur:(a.cur j).length≤M:=(sizes.2.2 j live).1
    have wire:mv.op.wire.length≤M:=(sizes.2.2 j live).2
    have fields:=Suspend.message_size mv.op
    have in_:(enter self (Suspend.source mv)).length≤L:=by
      change (enter self (pair origin (a.cur j))).length≤L
      simp only [enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length,NativeDfsLeaf.Product.pair_size]
      dsimp only [L];omega
    have out:(event region self mv).code.length≤L:=by
      unfold event;split
      · change mv.op.value.length+1≤L;dsimp only [L];omega
      · change (false::true::pair (enter region (pair origin (pair (tally mv.op.key.vertex) mv.op.key.ports))) (Frames.save self (pair origin mv.op.value))).length≤L
        simp only [enter,Frames.save,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_append,ResidueSegments.unary_length]
        dsimp only [L];omega
    have small:(Suspend.source mv).length+mv.op.wire.length≤L:=by
      change (pair origin (a.cur j)).length+mv.op.wire.length≤L;rw [NativeDfsLeaf.Product.pair_size];dsimp only [L];omega
    have local_:=Nat.mul_le_mul_left dr.A (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) dr.e)
    have over:=Nat.mul_le_mul_left m.A (Nat.pow_le_pow_left (Nat.add_le_add_right in_ 1) m.e)
    obtain ⟨t,ht,exec⟩:=runs j live
    obtain ⟨u,hu,raw⟩:=dr.run_ mv t W exec
    let X:=dr.A*((Suspend.source mv).length+mv.op.wire.length+1)^dr.e
    have act:(ops self).takes (false::Suspend.source mv) (event region self mv).code u (X+W):=sel ▸ raw
    obtain ⟨v,hv,go⟩:=entering m self (Suspend.source mv) _ u (X+W) act
    let Y:=m.A*((enter self (Suspend.source mv)).length+1)^m.e
    change X≤dr.A*(L+1)^dr.e at local_;change Y≤m.A*(L+1)^m.e at over
    change v≤Y+u at hv;change u≤X+t at hu
    have physical:=space_mono go (show Y+(X+W)≤S by omega)
    exact (Suspend.One.of_return (in_.trans bytes) (out.trans bytes) physical).weaken (show 1+v≤P+T by omega)
  have resumes (j:ℕ) (live:j+1<a.count):let mv:=Suspend.move origin a j;let ans:=value mv.op.key
      One m.routine B S P (back self (pair origin mv.op.value) ans)
        (.advance (enter self (pair origin (continued mv.op.value ans)))):=by
    let mv:=Suspend.move origin a j;let ans:=value mv.op.key;let r:Suspend.Return:=⟨origin,mv.op.value,ans⟩
    have next:(continued mv.op.value ans).length≤M:=by have h:=(sizes.2.2 (j+1) live).1;rw [uses j live] at h;exact h
    have fields:mv.op.value.length+ans.length≤M:=by simp only [continued,List.length_cons,NativeDfsLeaf.Product.pair_size] at next;omega
    have raw:(ReturnBody r).length≤L:=by
      change (pair (pair origin mv.op.value) ans).length≤L
      simp only [NativeDfsLeaf.Product.pair_size];dsimp only [L];omega
    have in_:(back self (pair origin mv.op.value) ans).length≤L:=by
      simp only [back,Frames.save,StackFile.resume,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_append,ResidueSegments.unary_length]
      dsimp only [L];omega
    have out:(restored self r).code.length≤L:=by
      change (false::false::enter self (pair origin (continued mv.op.value ans))).length≤L
      simp only [enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length,NativeDfsLeaf.Product.pair_size];dsimp only [L];omega
    let X:=dr.A*((ReturnBody r).length+1)^dr.e;let Y:=m.A*((back self (pair origin mv.op.value) ans).length+1)^m.e
    have x:X≤dr.A*(L+1)^dr.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) _)
    have y:Y≤m.A*(L+1)^m.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right in_ 1) _)
    obtain ⟨u,hu,base⟩:=dr.back_ r
    have local_:(ops self).takes (true::ReturnBody r) (restored self r).code u X:=sel ▸ base
    obtain ⟨v,hv,ret⟩:=returning m self (pair origin mv.op.value) ans _ u X local_
    change u≤X at hu;change v≤Y+u at hv
    have real_:=space_mono ret (show Y+X≤S by omega)
    exact (Suspend.One.of_return (in_.trans bytes) (out.trans bytes) real_).weaken (show 1+v≤P by omega)
  have go:=played m.routine region self B S (P+T) P F level origin a value uses actions resumes child
  exact go.weaken (Nat.mul_le_mul_right _ count) le_rfl

end Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.GroundFrames.Driver.measured
