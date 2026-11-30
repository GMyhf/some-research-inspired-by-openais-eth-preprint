import Paper7.AlgebraPermissionExposedPinCount
import Paper7.AlgebraPermissionExposedReturnedSource

/-! Choosing all positive filler unit rows gives the same raw sign
for the distinguished child and for the complete probe. Its parity is
that of the original number of incidences, regardless of the geometry. -/
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
namespace Paper7.PermissionExposedPositiveReply
open DefinitionalCNF CNFCloning SourceFormula ExposureSeats PermissionExposedGeometry PermissionExposedRun
  PermissionExposedReturnedPins PermissionExposedReturnedSource PermissionExposedPinCount
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

theorem power (R:Type) [Ring R] (h:ℕ):(-1:R)^h=if h%2=0 then 1 else -1:=by
  have decomp:h=2*(h/2)+h%2:=by omega
  conv_lhs=>rw [decomp,pow_add,pow_mul]
  rw [neg_one_sq,one_pow,one_mul]
  by_cases even_:h%2=0
  · rw [even_,if_pos rfl,pow_zero]
  · have odd_:h%2=1:=by omega
    rw [if_neg even_,odd_,pow_one]

variable {V:Type} [Fintype V] (G:CNF V) (g:Geometry G)
theorem parity (p:ℕ):Fintype.card (LocalPins G g (fun _=>true) p)%2=Fintype.card (Position G)%2 ∧
    Fintype.card (ExposureSeats.Units g.slot)%2=Fintype.card (Position G)%2:=by
  let e:=PermissionUniversalLinearSize.exp (s G) (m G)
  have high:131072≤e:=(PermissionUniversalLinearSize.bounds ..).1
  have evenmass:total G=256*(3*2^(e-10)):=by
    change 3*2^(e-2)=_
    have factor:(2:ℕ)^(e-2)=2^8*2^(e-10):=by rw [←pow_add];congr 1;omega
    rw [factor];ring
  have local_:=local_exact G g (fun _=>true) p
  have all_:=global_exact G g
  rw [evenmass] at local_ all_
  omega

theorem units (p:ℕ):
    (PermissionExposedProbe.unitAt G g.slot g.good g.l g.c g.load (fun _=>true) p 0:FinitePrecision.Word p)=
      (-1)^(Fintype.card (Position G)) ∧
    ((∏t:Fin 64,PermissionExposedProbe.unitAt G g.slot g.good g.l g.c g.load (fun _=>true) p t:(FinitePrecision.Word p)ˣ):FinitePrecision.Word p)=
      (-1)^(Fintype.card (Position G)):=by
  let pol:=fun _:ExposureSeats.Units g.slot=>true
  have any_ {U:Type} [Fintype U]:((PermissionTransferPolarityProduct.total p (indexBit (fun _:U=>true)) (Fintype.card U)):
      FinitePrecision.Word p)=(-1)^Fintype.card U:=by
    rw [scans];simp [PermissionTransferPolarityProduct.atom]
  obtain ⟨a,b⟩:=parity G g p
  constructor
  · rw [←child_unit]
    change ((PermissionTransferPolarityProduct.total p (indexBit (fun _:LocalPins G g pol p=>true)) _):FinitePrecision.Word p)=_
    rw [any_,power,power,a]
  · rw [←probe_unit]
    rw [any_,power,power,b]

theorem readings (j p:ℕ) (positive:(2:FinitePrecision.Word p)^(p+1)=0):
    let pol:=fun _:ExposureSeats.Units g.slot=>true
    let y:ℤ:=PermissionUniversalSoft.soft (PermissionUniversalSoft.formula G) PermissionUniversalPath.mat
    child G g pol j=(-1:FinitePrecision.Word p)^(Fintype.card (Position G))*(y:FinitePrecision.Word p) ∧
    probe G g pol=(-1:FinitePrecision.Word p)^(Fintype.card (Position G))*(y:FinitePrecision.Word p):=by
  let pol:=fun _:ExposureSeats.Units g.slot=>true
  obtain ⟨lhs,rhs⟩:=units G g p
  exact ⟨(PermissionExposedWord.actual G g.slot g.good g.l g.c g.load 0 g.core pol p j).trans (congrArg (·*_) lhs),
    (PermissionExposedProbe.actual G g.slot g.good g.l g.c g.load 0 g.core pol p p positive).trans (congrArg (·*_) rhs)⟩

#print axioms parity
#print axioms readings
end Paper7.PermissionExposedPositiveReply
