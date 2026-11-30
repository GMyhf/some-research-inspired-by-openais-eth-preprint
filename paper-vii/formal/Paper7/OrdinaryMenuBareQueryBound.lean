import Paper7.OrdinaryMenuBareFixedQuery
import Paper7.OrdinaryMenuRootModulus

/-! The number of real queries in the original permission layout,
with its actual field degree and maximum nominal physical precision. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob NativeDfsControl NativeDfsControl.Files
open PermissionModulusSchedule NativePublicNumbers
private abbrev three_ : 3≤3:=by decide

def maximum (a:Host):ℕ:=Finset.univ.sup (fun i:Fin (many three_ (root a))=>nominal three_ ⟨root a,i⟩)
theorem original_bound (a:Host):(batch a).length≤(2*2^(root a).l.a)*((root a).l.M*(2*2^(root a).l.a-1)+1)*
    degree (root a).l.variables_*maximum a:=by
  have limit(i:Fin (many three_ (root a))):nominal three_ ⟨root a,i⟩≤maximum a:=by
    change nominal three_ ⟨root a,i⟩≤Finset.univ.sup (fun q:Fin (many three_ (root a))=>nominal three_ ⟨root a,q⟩)
    exact Finset.le_sup (f:=fun q:Fin (many three_ (root a))=>nominal three_ ⟨root a,q⟩) (Finset.mem_univ i)
  exact (by simpa only [widthA,(root a).exponent,fieldN,(root a).l.actual_degree 3 (root a).cut,pow_succ' 2 (root a).l.a] using size_bound a (maximum a) limit)

#print axioms original_bound
end Paper7.OrdinaryMenuPublic.FixedSigns
