import Paper7.AlgebraPermissionLucasPort
import Paper7.AlgebraPermissionUniversalLinearOriginal

/-! The same fixed transducer handles the actual four-slot word,
including the independently derived factor of nineteen. -/
namespace Paper7.PermissionLucasLinear
open FinitePrecision DefinitionalCNF CNFCloning SourceFormula PermissionUniversalLinearOriginal PermissionUniversalLinearChild
  PermissionUniversalLinearRanges PermissionUniversalLinearGeometry PermissionUniversalAugmentedSize
  PermissionUniversalSoft PermissionUniversalPath CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (three:∀c∈F,c.length≤3)
local notation "G₀" => encode F
local notation "N" => Fintype.card V
local notation "g" => geometry F three
local notation "ct" => Fintype.card {x:V→Bool // Holds F x}

theorem child (f:Input→Input) (uses:PermissionLucasPort.Reads f) (r p P dt:ℕ):
    let w:=precision G₀ N p P dt
    Fields.bits (f (PermissionLucasPort.input w (length_ N) (k0 G₀ N) (b3 G₀ N g w) (b5 G₀ N g) (b19 G₀ N)
      (old G₀) N (word G₀ N g w r)))=BitStream.low (N+1) ct []:=by
  let w:=precision G₀ N p P dt;let y:=soft (formula G₀) (mat^(length_ N))
  have size:=active G₀ N p P dt
  have paid:=ranges G₀ N (many F)
  have fit:=PermissionUniversalPathHeight.fits (2*pairs N) (k0 G₀ N) (m G₀ N) w (formula G₀)
    (PermissionUniversalFormula.boolean_rows G₀ (PermissionUniversalSize.positive_occ F)) paid.2.2.1 paid.2.1
    (by unfold m PermissionUniversalSchedule.mass;positivity) size
  have run:=uses w (length_ N) (k0 G₀ N) (b3 G₀ N g w) (b5 G₀ N g) (b19 G₀ N) (old G₀) N (word G₀ N g w r) y
    ((Nat.zero_le _).trans_lt size) (selected N).1 fit (PermissionUniversalLinearChild.physical G₀ N g w r)
  exact run.trans (congrArg (fun a:ℕ=>BitStream.low (N+1) a []) (PermissionUniversalLinearOriginal.recovered F three r p P dt))

#print axioms child
end Paper7.PermissionLucasLinear
