import Paper7.OrdinaryMenuBoundaryRanks
import Paper7.OrdinaryMenuProbeGeometry

/-! The positive-only packing as a complete probe target. Its raw edge
number is the public packet and slot number. Each column pointer returns
to the same physical packet independently of the internal packet naming. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary
open SourceSeats SourceHost SourceFilling NativePackets NativeNetwork
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open scoped Classical
variable {a b : ℕ} {U V : Type} [Fintype U] [Fintype V]
  (own : U×Bool→V) (l : V→Word a 64) (c : U→Word a 64) (w : Order U) (v : Order V)
  (ha : 0<a) (scarce : ∀x y,16*oldLoad own l c x y<SourceSeats.height a b)
variable (D : Probe.Data) (T : OrdinaryMenu.Tensors own (Integral D.s D.ell))

def target (t : FinitePrecision.Word (a+1)) : Target where
  field := D
  N := (SourceSeats.host own l c T b)
  m := (seats a 64 b).n
  v := (v.sum ((⟨a,64,oldLoad own l c,SourceSeats.height a b⟩ : FillFiles.Data).added.prod Order.bool)).n
  c := (w.sum (⟨a,64,oldLoad own l c,SourceSeats.height a b⟩ : FillFiles.Data).added).n
  edges := (seats a 64 b).name.trans (placement own l c w ha scarce)
  lefts := (v.sum ((⟨a,64,oldLoad own l c,SourceSeats.height a b⟩ : FillFiles.Data).added.prod Order.bool)).name
  rights := (w.sum (⟨a,64,oldLoad own l c,SourceSeats.height a b⟩ : FillFiles.Data).added).name
  a := a
  B := pages a 64 b
  F := pack (SourceSeats.host own l c T b) (placement own l c w ha scarce)
  t := t

theorem row_name (t : FinitePrecision.Word (a+1)) (i : Fin (seats a 64 b).n) :
    ((target own l c w v ha scarce D T t).F.rowWire.symm ((target own l c w v ha scarce D T t).edges i)).2=((seats a 64 b).name i).2 := by
  change (((seatChart a 64 b).trans (placement own l c w ha scarce)).symm ((placement own l c w ha scarce) ((seats a 64 b).name i))).2=_
  exact congrArg Prod.snd ((placement own l c w ha scarce).symm_apply_apply ((seats a 64 b).name i))

theorem column_name (t : FinitePrecision.Word (a+1)) (i : Fin (seats a 64 b).n) (j : Fin (2^a)) :
    (((target own l c w v ha scarce D T t).edge i).col j).val=((seats a 64 b).name.symm (((seats a 64 b).name i).1,j)).val := by
  let z := (seats a 64 b).name i
  let pos := ((seatChart a 64 b).trans (placement own l c w ha scarce)).symm ((placement own l c w ha scarce) z)
  change (((seats a 64 b).name.trans (placement own l c w ha scarce)).symm ((placement own l c w ha scarce) (page a 64 b pos.1,j))).val=_
  have same : page a 64 b pos.1=z.1 := by
    change page a 64 b (((seatChart a 64 b).trans (placement own l c w ha scarce)).symm ((placement own l c w ha scarce) z)).1=_
    simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    exact Equiv.apply_symm_apply _ _
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,same,z]

end Paper7.OrdinaryMenuPublic.Boundary
#print axioms Paper7.OrdinaryMenuPublic.Boundary.row_name
#print axioms Paper7.OrdinaryMenuPublic.Boundary.column_name
