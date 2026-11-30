import Paper7.GlobalParityCoordinates
import Paper7.GlobalParityNativeAddress
import Paper7.AlgebraPermissionExposedProbe

/-! At the actual negative-one orientation every edge matrix reduces to the
identity, and every actual filler unit reduces to one. The unchanged child
word therefore has the original bottom bit at all positive precisions. -/
noncomputable section
namespace Paper7.PermissionFixedMinusOneParity
open DefinitionalCNF CNFCloning PermissionUniversalSoft PermissionExposedGeometry
open scoped Classical
theorem matrix (i j:Bool):((PermissionUniversalPath.mat i j:ℤ):ZMod 2)=(1:Matrix Bool Bool (ZMod 2)) i j:=by
  obtain ⟨a,b,c,d⟩:=PermissionUniversalPath.entries
  cases i <;>cases j <;>simp only [a,b,c,d,Matrix.one_apply,ite_true] <;>decide
theorem count {V:Type} [Fintype V] (G:CNF V):
    ((soft (formula G) PermissionUniversalPath.mat:ℤ):ZMod 2)=(Nat.card {x//Holds G x}:ZMod 2):=by
  let ψ:=Int.castRingHom (ZMod 2)
  have same:ψ (soft (formula G) PermissionUniversalPath.mat)=ψ (soft (formula G) 1):=by
    rw [mapped,mapped];apply congrArg₂ soft rfl;funext i j
    rw [show ψ (PermissionUniversalPath.mat i j)=_ from matrix i j];cases i <;>cases j <;>simp [ψ]
  rw [PermissionUniversalSoft.count] at same
  simpa [ψ,Nat.card_eq_fintype_card] using same
def reduce (w:ℕ):FinitePrecision.Word (w+1)→+*ZMod 2:=ZMod.castHom (by rw [pow_succ];exact dvd_mul_left ..) _
theorem unit {w:ℕ} (u:(FinitePrecision.Word (w+1))ˣ):reduce w (u:FinitePrecision.Word (w+1))=1:=by
  have ok:=u.isUnit.map (reduce w)
  exact (GlobalParityCoordinates.bit _).resolve_left ok.ne_zero
theorem bit {w:ℕ} (x:FinitePrecision.Word (w+1)) (C:ℕ) (h:reduce w x=(C:ZMod 2)):x.val%2=C%2:=by
  have z:((x.val:ℕ):ZMod 2)=reduce w x:=by
    calc _=reduce w (x.val:FinitePrecision.Word (w+1)):=(map_natCast ..).symm
         _=_:=congrArg _ (ZMod.natCast_zmod_val x)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val (z.trans h)
theorem child {V:Type} [Fintype V] (G:CNF V) (g:Geometry G) (pol:ExposureSeats.Units g.slot→Bool) (w depth:ℕ):
    (PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol (w+1) depth).val%2=Nat.card {x//Holds G x}%2:=by
  apply bit
  rw [PermissionExposedWord.actual G g.slot g.good g.l g.c g.load 0 g.core pol (w+1),map_mul,unit,one_mul,map_intCast]
  exact count G
theorem full {V:Type} [Fintype V] (G:CNF V) (g:Geometry G) (pol:ExposureSeats.Units g.slot→Bool) (w:ℕ):
    (PermissionExposedProbe.probe G g.slot g.good pol (w+1)).val%2=Nat.card {x//Holds G x}%2:=by
  have nil:(2:FinitePrecision.Word (w+1))^(w+1)=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(w+1))
  apply bit
  rw [PermissionExposedProbe.actual G g.slot g.good g.l g.c g.load 0 g.core pol (w+1) w nil,map_mul,unit,one_mul,map_intCast]
  exact count G
#print axioms full
#print axioms child
end Paper7.PermissionFixedMinusOneParity
end
