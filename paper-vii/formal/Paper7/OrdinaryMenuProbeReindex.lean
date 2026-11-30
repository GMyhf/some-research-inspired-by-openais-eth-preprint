import Paper7.OrdinaryMenuPhysicalOrdinate
import Paper7.OrdinaryMenuRootPoints

/-! A change of proof of the root exponents preserves the numerical
retained point, its original nine sheet fields and the physical bit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
open NativeMesh NativeDfsSchedule NativeDfsActive PermissionModulusSchedule

def toPoint {a b u v:ℕ} (size:a=b) (levels:u=v) (t:Points a u):Points b v:=size ▸ levels ▸ t

theorem toPoint_value {a b u v:ℕ} (size:a=b) (levels:u=v) (t:Points a u):
    (toPoint size levels t).val.val=t.val.val:=by cases size;cases levels;rfl

theorem toPoint_mode {a b u v:ℕ} (size:a=b) (levels:u=v) (t:Points a u):
    Layout.RootJob.mode size.symm (toPoint size levels t).val=t.val:=by cases size;cases levels;rfl

theorem toPoint_field {a b u v:ℕ} (size:a=b) (levels:u=v) (t:Points a u) (E p:ℕ) (k:Fin 9):
    Point.sheet E p (toPoint size levels t) k=Point.sheet E p t k:=by cases size;cases levels;rfl

private theorem probe_eq {d e:Probe.Data} (s:d.s=e.s) (w:d.w=e.w) (ell:d.ell=e.ell) (i:d.i=e.i):d=e:=by
  cases d
  cases e
  dsimp only at s w ell i
  cases s
  cases w
  cases ell
  cases i
  rfl

theorem same_probe (F:Kernel) (d e:Probe.Data) (deg:degree d.s=degree e.s) (w:d.w=e.w)
    (ell:d.ell=e.ell) (i:d.i=e.i) (r c b:ℕ):digit F d r c b=digit F e r c b:=
  (original_digit F d e.s deg r c b).trans
    (congrArg (fun v=>digit F v r c b) (probe_eq (d:=withSize d e.s deg) (e:=e) rfl w ell i))

#print axioms toPoint_field
#print axioms same_probe
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
