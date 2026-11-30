import Paper7.OrdinaryMenuProbeReindex

/-! Project a complete physical ordinate to an output bit before
instantiating its graph and point. The coefficient and the four public
address numbers remain unchanged. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
open NativeDfsActive NativeDfsLagrange.Original PermissionJetRingRegisters PermissionModulusSchedule

def reduced (F:Kernel) (d:Probe.Data) : AlgebraWord d.f d.w d.ell :=
  Placed.reduceAt d.f d.w d.ell (F d.f d.ell (NativeDfsProbe.Integral.liftPoint d.f d.ell (degree d.s) d.i))

theorem project (F:Kernel) (d:Probe.Data) (y:AlgebraWord d.f d.w d.ell) (same:y=reduced F d) (r c i:ℕ):
    (array d.f d.hm d.deg y r c).val.testBit i=digit F d r c i:=
  congrArg (fun v=>(array d.f d.hm d.deg v r c).val.testBit i) same

theorem change_probe {X:Type} (family:X→Kernel) {old new:X} (mode:old=new) (d e:Probe.Data)
    (deg:degree d.s=degree e.s) (width:d.w=e.w) (ell:d.ell=e.ell) (j:d.i=e.i) (r c i:ℕ):
    digit (family old) d r c i=digit (family new) e r c i:=by
  subst new
  exact same_probe (family old) d e deg width ell j r c i

#print axioms project
#print axioms change_probe
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
