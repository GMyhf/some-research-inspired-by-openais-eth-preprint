import Paper7.OrdinaryMenuLiteralLayout
import Paper7.OrdinaryMenuDigitFiles

/-! Every number enumerated in the linear unit layout is obtained from
the encoded formula. Public powers use the actual logarithm bound before
enumeration, with no unary expansion of arbitrary binary declarations. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceSeats NativePhysicalSlots.Packing
attribute [local irreducible] Prints Computes

def allowance(p:Formula):ℕ:=128*PermissionUniversalSchedule.input (s0 p) (length_ p)
theorem allowance_file:Num source allowance:=Capped.totalize (mul (const source 128)
  (plus (plus old_size.computes (mul (const source 2) occurrences.computes)) (const source 2)))
theorem bound(p:Formula):2^lam p≤allowance p:=(PermissionUniversalSchedule.sizes ..).2.2.le

theorem pow_ (j:Formula→ℕ)(num:Num source j)(le:∀p,j p≤lam p):Num source (fun p=>2^j p):=
  DigitFiles.power (fun p=>(Nat.pow_le_pow_right (by decide:0<2) (le p)).trans (bound p)) num allowance_file
theorem length_file:Num source (fun p=>2^ar p):=pow_ ar dim_ (fun p=>by unfold ar;omega)
theorem label_file:Num source (fun p=>64^ar p):=by
  have x:=pow_ (fun p=>6*ar p) (Capped.totalize (mul (const source 6) dim_.computes))
    (fun p=>by change 6*(2*(lam p/131072))≤lam p;omega)
  exact x.congr (fun p=>congrArg tally (pow_mul (2:ℕ) 6 (ar p)))
theorem batches_file:Num source blocks:=by
  let e:=fun p=>lam p-(15*ar p+4)
  have t:Num source e:=Capped.totalize (minus clock_.computes (plus (mul (const source 15) dim_.computes) (const source 4)))
  exact Capped.totalize (mul (const source 3) (pow_ e t (fun _=>Nat.sub_le ..)).computes)
theorem quarter_file:Num source chunks:=by
  let e:=fun p=>2*ar p-1
  have t:Num source e:=Capped.totalize (minus (mul (const source 2) dim_.computes) (const source 1))
  exact Capped.totalize (mul batches_file.computes (pow_ e t (fun p=>by dsimp [e,ar];omega)).computes)
def baseHeight(p:Formula):=height (ar p) (chunks p)
theorem height_file:Num source baseHeight:=Capped.totalize (mul (mul quarter_file.computes (const source 4)) length_file.computes)
def mass(p:Formula):=PermissionUniversalSchedule.mass (lam p)
theorem mass_file:Num source mass:=by
  let e:=fun p=>lam p-2
  have t:Num source e:=Capped.totalize (minus clock_.computes (const source 2))
  exact Capped.totalize (mul (const source 3) (pow_ e t (fun _=>Nat.sub_le ..)).computes)
theorem actual_mass(p:Formula)(order:15*ar p+4≤lam p)(positive:0<ar p):
    NativePackets.wires (full (ar p) (pages (ar p) 64 (2*chunks p)))=mass p:=
  OrdinaryMenu.printed_wires (lam p) (ar p) order positive
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.height_file
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.mass_file
