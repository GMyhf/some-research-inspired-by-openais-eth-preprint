import Paper7.OrdinaryMenuPublicBase
import Paper7.OrdinaryMenuMarkerNames
import Paper7.OrdinaryMenuPaddedSize

/-! The public CNF printer orders original parity-correction and filler
units first, then the subdivision columns of the signed marker batches.
The same ordinals name both half-wires of each appended literal. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceHost SourceFilling NativeNetwork MarkerBatch MarkerHost
open scoped Classical
def publicBlocks (a h:ℕ):Order (Fin (MarkedSeats.blocks a 64 h)):=
  let o:=(cells a 64).prod (Order.fin h)
  ⟨o.n,o.name.trans (MarkedSeats.key a 64 h).symm⟩
def packets (a:ℕ):Order (Pkt a):=(⟨2,(ZMod.finEquiv 2).toEquiv⟩:Order Bit).prod (bits a)
def unitNames (a h:ℕ):Order (Units (MarkedSeats.blocks a 64 h) a):=
  let v:=(publicBlocks a h).prod ((Order.fin (2^a)).prod ((bits a).prod (bits a)))
  ⟨v.n,v.name.trans (MarkerNames.tags a _)⟩

variable {a h:ℕ} {U V:Type} [Fintype U] [Fintype V]
  (own:U×Bool→V) (l:V→Word a 64) (c:U→Word a 64)
abbrev newNames:=(⟨a,64,oldLoad own l c,height a (OrdinaryMenu.baselineQuarter a h)⟩:FillFiles.Data).added

section Clauses
open OrdinaryMenuCore.Padded SourceFormula CNFCloning DefinitionalCNF
variable {X : Type} (F : CNF X) (row : Nodes F→Word a 64) (col : Position F→Word a 64)
local notation "base" => newNames (h:=h) (sideOwner F) row col
local notation "units" => unitNames a h
abbrev completionOrder : Order (Additional (h:=h) F row col) := (base).sum units
theorem completion_name : (completionOrder (h:=h) F row col).name=((base).sum units).name := rfl

theorem baseline_name (i : Fin (base).n) :
    (completionOrder (h:=h) F row col).name (i.castAdd (units).n)=.inl ((base).name i) := by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (i.castAdd (units).n))=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl
theorem marker_name (i : Fin (units).n) :
    (completionOrder (h:=h) F row col).name (Fin.natAdd (base).n i)=.inr ((units).name i) := by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd (base).n i))=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl
theorem baseline_polarity (i : Fin (base).n) :
    fixed F row col (completionOrder (h:=h) F row col).name (i.castAdd (units).n)=true := by
  rw [fixed,baseline_name];rfl
theorem marker_polarity (i : Fin (units).n) :
    fixed F row col (completionOrder (h:=h) F row col).name (Fin.natAdd (base).n i)=polarity ((units).name i) := by
  rw [fixed,marker_name];rfl
end Clauses
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.baseline_name
#print axioms Paper7.OrdinaryMenuPublic.marker_name
#print axioms Paper7.OrdinaryMenuPublic.marker_polarity
