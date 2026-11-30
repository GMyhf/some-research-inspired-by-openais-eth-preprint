import Paper7.OrdinaryMenuExplicitPositiveBit
import Paper7.OrdinaryMenuBoundaryEnumeration

/-! The positive-only packing emits its complete list of addresses on the
compact CNF. A single counting call returns each requested probe digit at
the declared polynomial scale. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
open NormalBarrier.QuotientRecovery
open Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Boundary.Literal.Original
attribute [local irreducible] Prints Computes
variable {δ:ℕ} (three:3≤δ)
def batch (j:Job (δ:=δ)):=(shape three).asks (fun q=>query three (hit three q)) j

theorem issued : Prints (raw (δ:=δ)) (fun j=>FoldFiles.frames (batch three j)):=by
  have file:Prints (Address.compact (δ:=δ) (three:=three)) (query three):=
    address_map (((copy LiteralFiles.source).second).reindex (body three)) (node_ three) (probe_ three) (coord_ three) (digit_ three)
  exact (programs three).questions _ ((compact_files three).then_ (file.reindex (hit three)))

#print axioms issued
#print axioms one
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
