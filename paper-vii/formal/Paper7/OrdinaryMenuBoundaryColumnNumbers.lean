import Paper7.OrdinaryMenuBoundaryTarget
import Paper7.OrdinaryMenuSeatNumbers
import Paper7.GlobalLayoutCatalogWriter

/-! Work with the literal public packet order before specializing its
vertex and wire types to the source CNF. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary
open SourceSeats SourceHost SourceFilling NativePackets NativeNetwork
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open scoped Classical
variable {a b : ℕ} {U V : Type} [Fintype U] [Fintype V]
  (own : U×Bool→V) (l : V→Word a 64) (c : U→Word a 64) (w : Order U) (v : Order V)
  (ha : 0<a) (scarce : ∀x y,16*oldLoad own l c x y<SourceSeats.height a b)
variable (D : Probe.Data) (T : OrdinaryMenu.Tensors own (Integral D.s D.ell))
def placeEntry (a b:ℕ) (i:Fin (seats a 64 b).n):SeatFiles.Entry:=⟨a,b,(seats a 64 b).name i⟩
private theorem packetNumber (e:SeatFiles.Entry) (j:Fin (2^e.a)):
    ((seats e.a 64 e.b).name.symm (e.z.1,j)).val=j.val+2^e.a*e.page:=rfl
theorem numeric_pointer (t:FinitePrecision.Word (a+1)) (i:Fin (seats a 64 b).n) (j:Fin (2^a)):
    (((target own l c w v ha scarce D T t).edge i).col j).val=j.val+2^a*(placeEntry a b i).page:=
  (column_name own l c w v ha scarce D T t i j).trans (packetNumber (placeEntry a b i) j)

attribute [local irreducible] Prints Computes
theorem read_names {X:Type} (s:X→Files.Word) (obj:X→Affine)
    (num:Num s (fun q=>(obj q).G.cols (obj q).p))
    (positions:Num (indexed s (fun q=>(obj q).G.cols (obj q).p))
      (fun p=>( (obj p.1).col p.2).val)):
    Prints s (Affine.names∘obj):=
  GlobalLayout.CatalogWriter.frames (fun (q:X) j=>tally ((obj q).col j).val) num positions
#print axioms numeric_pointer
#print axioms read_names
end Paper7.OrdinaryMenuPublic.Boundary
