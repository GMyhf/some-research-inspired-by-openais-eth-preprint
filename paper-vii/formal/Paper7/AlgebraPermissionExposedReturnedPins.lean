import Paper7.AlgebraPermissionTransferPolarityProduct
import Paper7.AlgebraPermissionExposedRun

/-! The physical unit rows are in the same order as the actual signed
singleton clauses. Restricting to the designated group supplies its
unit, while the disjoint group fibers give the full probe unit. -/
namespace Paper7.PermissionExposedReturnedPins
open Finset DefinitionalCNF CNFCloning SourceSeats SourceFormula ExposureSeats ExposedOrdinary NativeNetwork
  PermissionExposedGeometry PermissionTransferPolarityProduct
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def indexBit {U:Type} [Fintype U] (pol:U→Bool) (i:ℕ):Bool:=
  if ok:i<Fintype.card U then pol ((Fintype.equivFin U).symm ⟨i,ok⟩) else false
theorem at_index {U:Type} [Fintype U] (pol:U→Bool) (i:Fin (Fintype.card U)):indexBit pol i=pol ((Fintype.equivFin U).symm i):=by
  simp only [indexBit,dif_pos i.isLt]
theorem scans {U:Type} [Fintype U] (pol:U→Bool) (p:ℕ):total p (indexBit pol) (Fintype.card U)=∏i:U,atom p (pol i):=
  reordered p _ (indexBit pol) pol (Fintype.equivFin U).symm (at_index pol)

variable {V:Type} [Fintype V] (G:CNF V) (g:Geometry G) (pol:ExposureSeats.Units g.slot→Bool) (p:ℕ)
local notation "T" => PermissionUniversalWord.old G p
local notation "P" => packing (sideOwner G) g.slot g.good T pol
local notation "O" => groups (sideOwner G) g.l g.c g.slot g.good g.load T pol 0
noncomputable abbrev LocalPins:=Pin (sideOwner G) T pol P O (0:Fin 64)
noncomputable abbrev localBits:=indexBit (fun x:LocalPins G g pol p=>pol x.val)

theorem child_unit:total p (localBits G g pol p) (Fintype.card (LocalPins G g pol p))=
    PermissionExposedProbe.unitAt G g.slot g.good g.l g.c g.load pol p 0:=by
  rw [localBits,scans,group_];rfl

set_option maxHeartbeats 1800000 in
theorem probe_unit:total p (indexBit pol) (Fintype.card (ExposureSeats.Units g.slot))=
    ∏j:Fin 64,PermissionExposedProbe.unitAt G g.slot g.good g.l g.c g.load pol p j:=by
  rw [scans];symm
  let cls:=fun i:ExposureSeats.Units g.slot=>(groups (sideOwner G) g.l g.c g.slot g.good g.load T pol 0).rg (.inr (i,true))
  calc (∏j:Fin 64,PermissionExposedProbe.unitAt G g.slot g.good g.l g.c g.load pol p j)=
      ∏j:Fin 64,∏i:Pin (sideOwner G) T pol P O j,atom p (pol i.val):=by
        apply prod_congr rfl;intro j _
        rw [group_];rfl
       _=∏i:ExposureSeats.Units g.slot,atom p (pol i):=by
        let E:(Σj:Fin 64,Pin (sideOwner G) T pol P O j)≃ExposureSeats.Units g.slot:=Equiv.sigmaFiberEquiv cls
        let f:=fun i:ExposureSeats.Units g.slot=>atom p (pol i)
        exact (Fintype.prod_sigma (f:=fun q=>f (E q))).symm.trans (E.prod_comp f)

theorem single_row (i:Fin (Fintype.card (ExposureSeats.Units g.slot))):
    (PermissionExposedFile.singles (V:=V) pol)[i.val]?=
      some [(Sum.inr ((Fintype.equivFin (ExposureSeats.Units g.slot)).symm i),indexBit pol i)]:=by
  have bound:i.val<(PermissionExposedFile.singles (V:=V) pol).length:=by
    rw [PermissionExposedFile.singles,List.length_ofFn];exact i.isLt
  rw [at_index,List.getElem?_eq_getElem bound];simp only [PermissionExposedFile.singles,List.getElem_ofFn]

#print axioms child_unit
#print axioms probe_unit
#print axioms single_row
end Paper7.PermissionExposedReturnedPins
