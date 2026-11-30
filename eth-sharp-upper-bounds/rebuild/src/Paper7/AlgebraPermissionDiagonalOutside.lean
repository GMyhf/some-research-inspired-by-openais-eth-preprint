import Paper7.AlgebraPermissionDiagonalChild
import Paper7.FinitePrecisionOnlyZero

/-! Outside the reserved group every owned column is a filler, and
each is inspected once by the actual succeeding negative row. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionDiagonalOutside
open Finset SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalVertex ZeroMode PermissionDiagonalLayout PermissionDiagonalChecks
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "NW" => Netw γ ids own T
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionDiagonalSeats.Units γ ids=>false)
local notation "t" => prev (k+2)
local notation "ha" => PermissionUniversalStrandOwners.pos k
variable (g:Fin r) (ng:g≠γ 0)
local notation "F" => FCol γ ids align own T g
local notation "B" => FRow γ ids align own T g
local notation "π" => perm γ ids align own T g
local notation "Ins" => FRow γ ids align own T g

def col:F≃Owned L O g where
  toFun f:=⟨.inr (.inr f.val),f.property⟩
  invFun x:=match x with
    | ⟨.inl e,h⟩=>False.elim (ng (h.symm.trans (old_col γ ids align own T e)))
    | ⟨.inr (.inl u),h⟩=>False.elim (ng (h.symm.trans (special_col γ ids align own T u)))
    | ⟨.inr (.inr f),h⟩=>⟨f,h⟩
  left_inv _:=rfl
  right_inv x:=by
    rcases x with ⟨e|u|f,h⟩
    · exact (ng (h.symm.trans (old_col γ ids align own T e))).elim
    · exact (ng (h.symm.trans (special_col γ ids align own T u))).elim
    · rfl

def row:B↪Vert L O g where
  toFun f:=⟨.inr (.inr f.val,true),f.property⟩
  inj' _ _ eq:=Subtype.ext (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val eq))).1)

noncomputable def term (x:Owned L O g→Bool) (v:Vert L O g):R:=
  table (N:=NW) v.val (-1) (fun e=>rowEmbed L O g (route (O).tiles t g (assign L O D (fun u=>x u.1))) e.val)

include ng in
theorem prod_ (x:Owned L O g→Bool):
    (∏v:Vert L O g,term γ ids align own T g x v)=
      ∏f:F,PermissionUniversalFiller.test (x (col γ ids align own T g ng f)):=by
  let ins:=row γ ids align own T g
  let factorRow:=term γ ids align own T g x
  have reduced:(∏v,factorRow v)=∏f,factorRow (ins f):=PermissionUniversalExtra.ones ins factorRow (by
    rintro ⟨v|⟨u|f,s⟩,h⟩ outside
    · exact (ng (h.symm.trans (old_row γ ids align own T v))).elim
    · exact (ng (h.symm.trans (special_row γ ids align own T u s))).elim
    · cases s
      · unfold factorRow term;rw [PermissionUniversalLocal.unary];rfl
      · exact (outside ⟨⟨f,h⟩,rfl⟩).elim)
  change (∏v,factorRow v)=_
  rw [reduced,←(π).prod_comp (fun f:F=>PermissionUniversalFiller.test (R:=R) (x (col γ ids align own T g ng f)))]
  apply prod_congr rfl;intro f _
  change table (N:=NW) (.inr (.inr f.val,true)) _ _=_
  rw [PermissionUniversalLocal.unary]
  exact congrArg (PermissionUniversalSoft.kernel (-1:R) false) (physical_spin L O D S ha t (printed 0)
    (PermissionUniversalStrandOwners.active _) (first γ ids align own T f.val) f.property x)

noncomputable abbrev value (n:ℕ):R:=contraction (SelectedRecurrence.childNet S ha t (0:R) L O (ZeroMode.empty S 0 n) g)

include ng in
theorem child (φ:TruncatedProbeMenu.Base→+*R) (n:ℕ):
    value γ ids align own T g n=(3:R)^Fintype.card F:=by
  classical
  unfold value
  have actual:=PermissionUniversalVertex.physical (n:=n) L O D S ha t 0 (-1:R) (PermissionUniversalMatrix.previous φ (L).P) (printed 0) g
  apply actual.trans
  change (∑x:Owned L O g→Bool,∏v:Vert L O g,term γ ids align own T g x v)=_
  simp_rw [prod_ γ ids align own T g ng]
  have gather (x:Owned L O g→Bool):
      (∏f:F,PermissionUniversalFiller.test (R:=R) (x (col γ ids align own T g ng f)))=
        ∏w:Owned L O g,PermissionUniversalFiller.test (R:=R) (x w):=
    (col γ ids align own T g ng).prod_comp (fun w=>PermissionUniversalFiller.test (R:=R) (x w))
  simp_rw [gather]
  rw [Fintype.card_congr (col γ ids align own T g ng)]
  have h:=prod_univ_sum (fun _:Owned L O g=>univ) (fun _ (z:Bool)=>PermissionUniversalFiller.test (R:=R) z)
  simpa only [Fintype.piFinset_univ,PermissionUniversalFiller.prices.1,prod_const,card_univ] using h.symm

#print axioms prod_
#print axioms child
end Paper7.PermissionDiagonalOutside
