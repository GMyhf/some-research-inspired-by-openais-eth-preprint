import Paper7.RegionDemandFrameCalls
/-! Charge the two actual dispatches of a split subroutine. The child's
time is absent from these two physical steps. Timers of the linked
evaluation are obtained by adding the child's own measured bill. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def extent (to_ here:ℕ) (src req ans:Word) (e:Event):ℕ:=
  (enter here src).length+(call to_ here req src).code.length+(back here src ans).length+e.code.length

theorem extent_le (to_ here:ℕ) (src req ans:Word) (e:Event):
    extent to_ here src req ans e≤16*(to_+here+src.length+req.length+ans.length+e.code.length+1):=by
  simp only [extent,enter,call,back,save,StackFile.resume,Event.code,NativeDfsLeaf.Product.pair_size,
    List.length_cons,List.length_append,ResidueSegments.unary_length];omega

def cost (a e b f n:ℕ):ℕ:=1+a*(n+1)^e+b*(n+1)^f

theorem two_steps {α:Type} {src req ans:α→Word} {e:α→Event} {ops:Fin n→Routine} (m:Table ops) (i j:Fin n)
    (s:CallSite src req ans e j i) (selected:ops i=s.routine) (v:α) (L M W:ℕ)
    (size:extent j i (src v) (req v) (ans v) (e v)≤L) (bytes:L≤M) (room:cost m.A m.e s.A s.e L≤W):
    let P:=cost m.A m.e s.A s.e L
    Suspend.One m.routine M W P (enter i (src v)) (call j i (req v) (src v)) ∧
    Suspend.One m.routine M W P (back i (src v) (ans v)) (e v):=by
  let x:=enter i (src v);let c:=call j i (req v) (src v);let r:=back i (src v) (ans v);let z:=pair (src v) (ans v)
  have cap:x.length+c.code.length+r.length+(e v).code.length≤L:=size
  have cp:(src v).length≤x.length:=by simp only [x,enter,save,List.length_cons,List.length_append];omega
  have cr:z.length≤r.length:=by simp only [z,r,back,save,StackFile.resume,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_append];omega
  have localfee (l:ℕ) (sm:l≤L):s.A*(l+1)^s.e≤s.A*(L+1)^s.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sm 1) _)
  have dispatch (l:ℕ) (sm:l≤L):m.A*(l+1)^m.e≤m.A*(L+1)^m.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sm 1) _)
  have budget:1+m.A*(L+1)^m.e+s.A*(L+1)^s.e≤W:=room
  constructor
  · obtain ⟨t,ht,go⟩:=s.start v
    have leg:(ops i).takes (false::src v) c.code t (s.A*((src v).length+1)^s.e):=selected ▸ go
    obtain ⟨u,hu,ret⟩:=entering m i (src v) c t _ leg
    have a:=localfee _ (cp.trans (by omega));have b:=dispatch x.length (by omega)
    change u≤m.A*(x.length+1)^m.e+t at hu;change t≤s.A*((src v).length+1)^s.e at ht
    have actual:=space_mono ret (show m.A*(x.length+1)^m.e+s.A*((src v).length+1)^s.e≤W by omega)
    exact (Suspend.One.of_return (show x.length≤M by omega) (show c.code.length≤M by omega) actual).weaken (show 1+u≤1+m.A*(L+1)^m.e+s.A*(L+1)^s.e by omega)
  · obtain ⟨t,ht,go⟩:=s.resume_ v
    have leg:(ops i).takes (true::z) (e v).code t (s.A*(z.length+1)^s.e):=selected ▸ go
    obtain ⟨u,hu,ret⟩:=returning m i (src v) (ans v) (e v) t _ leg
    have a:=localfee _ (cr.trans (by omega));have b:=dispatch r.length (by omega)
    change u≤m.A*(r.length+1)^m.e+t at hu;change t≤s.A*(z.length+1)^s.e at ht
    have actual:=space_mono ret (show m.A*(r.length+1)^m.e+s.A*(z.length+1)^s.e≤W by omega)
    exact (Suspend.One.of_return (show r.length≤M by omega) (show (e v).code.length≤M by omega) actual).weaken (show 1+u≤1+m.A*(L+1)^m.e+s.A*(L+1)^s.e by omega)

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.two_steps
