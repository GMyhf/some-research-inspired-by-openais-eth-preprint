import Paper7.OrdinaryMenuOrderedScope
import Paper7.OrdinaryMenuOrderedLocal
import Paper7.MainUniformScanLayout
import Paper7.OrdinaryMenuPaddedOwnedReadout

/-! MAIN jet records on the actual incidence-numbered scope. Each factor
uses the original scope fiber, every row is the scanner's physical row,
and the group owner is the directory's own factor code at that time. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainReadout
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedExtents OrderedMain
open MainUniform MainLayout MainGroups MainUniform.ScanLayout
open Finset Polynomial MvPolynomial
open scoped Classical BigOperators Polynomial
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

def boolFactor {I R : Type} [Fintype I] [CommRing R] (sign : I→Bool) : MvPolynomial I R :=
  1-∏j : I,if sign j then 1-MvPolynomial.X j else MvPolynomial.X j

theorem boolFactor_congr {I R : Type} [Fintype I] [CommRing R]
    (x y : I→Bool) (same : ∀i,x i=y i) : boolFactor (R:=R) x=boolFactor y :=
  congrArg (boolFactor (R:=R)) (funext same)

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)
  (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k))
variable (bins : OrderedScope.BinCapacity p fixed sites groups)
  (ports : OrderedScope.PortCapacity p fixed sites groups)
local notation "scope₀" => OrderedScope.bounded p fixed sites groups bins ports
variable {L : Type} [Field L] [Algebra ℚ L]

def signs (x : Port p.N p.k → Bool) (i : Fin (scope₀).I) : Bool :=
  OrderedLocal.signs p fixed x ((ids p.F fixed).name i)

def formula (x : Port p.N p.k → Bool) (f : Fin (scope₀).F) : MvPolynomial (Occ scope₀ f) L :=
  boolFactor (fun j=>signs p fixed sites groups bins ports x j.val)

theorem named_factor (i : Fin (scope₀).I) : (scope₀).fac i=((ids p.F fixed).name i).1 := rfl

theorem owner_eq (t : Fin (scope₀).Q) (e : Port p.N p.k) :
    OrderedLocal.owner p fixed (fun f=>(scope₀).fgroup f t) e=
      OrderedMain.owner p fixed sites groups e t := rfl

theorem sign_local (x y : Port p.N p.k→Bool) (t : Fin (scope₀).Q) (g : Fin (scope₀).r)
    (same : ∀e,OrderedMain.owner p fixed sites groups e t=g→x e=y e)
    (i : Fin (scope₀).I) (owned : (scope₀).fgroup ((scope₀).fac i) t=g) :
    signs p fixed sites groups bins ports x i=signs p fixed sites groups bins ports y i := by
  have localSame : ∀e,OrderedLocal.owner p fixed (fun f=>(scope₀).fgroup f t) e=g→x e=y e :=
    fun e he=>same e ((owner_eq p fixed sites groups bins ports t e).symm.trans he)
  have rowOwned : (scope₀).fgroup ((ids p.F fixed).name i).1 t=g :=
    (congrArg (fun f : Fin (scope₀).F=>(scope₀).fgroup f t)
      (named_factor p fixed sites groups bins ports i)).symm.trans owned
  exact OrderedLocal.signs_local p fixed (fun f=>(scope₀).fgroup f t) x y g
    localSame ((ids p.F fixed).name i) rowOwned

omit [Algebra ℚ L] in
theorem factor_local (x y : Port p.N p.k → Bool) (t : Fin (scope₀).Q) (g : Fin (scope₀).r)
    (same : ∀e,OrderedMain.owner p fixed sites groups e t=g→x e=y e)
    (f : Fin (scope₀).F) (owned : (scope₀).fgroup f t=g) :
    formula (L:=L) p fixed sites groups bins ports x f=
      formula p fixed sites groups bins ports y f := by
  apply boolFactor_congr
  intro j
  exact sign_local p fixed sites groups bins ports x y t g same j.val
    ((congrArg (fun f : Fin (scope₀).F=>(scope₀).fgroup f t) j.property).trans owned)

def value (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t))
    (g : Fin (scope₀).r) (x : Port p.N p.k → Bool) : L[X] :=
  groupValue (ScanLayout.layout scope₀ lo width t) (ScanLayout.rows scope₀ lo width points)
    (points t) (formula p fixed sites groups bins ports x) weight mask g z

theorem group_local (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t))
    (g : Fin (scope₀).r) (x y : Port p.N p.k → Bool)
    (same : ∀e,OrderedMain.owner p fixed sites groups e t=g→x e=y e) :
    value p fixed sites groups bins ports lo width points t weight mask z g x=
      value p fixed sites groups bins ports lo width points t weight mask z g y := by
  unfold value groupValue
  apply congrArg (fun value : L[X]=>_ * value)
  apply prod_congr rfl
  intro f hf
  have owned : (scope₀).fgroup f t=g := (mem_filter.mp hf).2
  exact congrArg (fun factor : MvPolynomial (Occ scope₀ f) L=>
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i=>argument (ScanLayout.rows scope₀ lo width points) (points t)
        (MainMeasurements.joinBits (ScanLayout.layout scope₀ lo width t).coords z) mask ⟨f,i⟩) factor)
    (factor_local p fixed sites groups bins ports x y t g same f owned)

def fill (t : Fin (scope₀).Q) (g : Fin (scope₀).r)
    (x : {e : Port p.N p.k // OrderedMain.owner p fixed sites groups e t=g} → Bool) :
    Port p.N p.k → Bool :=
  fun e => if h : OrderedMain.owner p fixed sites groups e t=g then x ⟨e,h⟩ else false

def localGroup (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t)) (g : Fin (scope₀).r)
    (x : {e : Port p.N p.k // OrderedMain.owner p fixed sites groups e t=g} → Bool) : L[X] :=
  value p fixed sites groups bins ports lo width points t weight mask z g
    (fill p fixed sites groups bins ports t g x)

theorem reads_group (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t)) (g : Fin (scope₀).r)
    (x : Port p.N p.k → Bool) :
    localGroup p fixed sites groups bins ports lo width points t weight mask z g (fun e=>x e.val)=
      value p fixed sites groups bins ports lo width points t weight mask z g x := by
  apply group_local
  intro e he
  simp only [fill,dif_pos he]

def jet {J : ℕ} (read : Fin J → L) (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t)) :
    OwnedReadout.Jet (OrderedMain.owner p fixed sites groups) L J where
  coord:=t
  weight:=read
  group:=localGroup p fixed sites groups bins ports lo width points t weight mask z

theorem jet_value {J : ℕ} (read : Fin J → L) (lo width : ℕ) (points : Fin (scope₀).Q → ℚ) (t : Fin (scope₀).Q)
    (weight : Fin (scope₀).V → Bool → L) (mask : Finset (Fin (scope₀).V))
    (z : layoutBits (ScanLayout.layout scope₀ lo width t)) (x : Port p.N p.k → Bool) :
    OwnedReadout.jetValue (OrderedMain.owner p fixed sites groups)
      (jet p fixed sites groups bins ports read lo width points t weight mask z) x=
      JetEntrances.read read
        (∏g : Fin (scope₀).r,value p fixed sites groups bins ports lo width points t weight mask z g x) := by
  change JetEntrances.read read
    (∏g : Fin (scope₀).r,localGroup p fixed sites groups bins ports lo width points t weight mask z g (fun e=>x e.val))=_
  simp only [reads_group]

end Paper7.OrdinaryMenuPublic.OrderedMainReadout
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.boolFactor_congr
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.named_factor
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.owner_eq
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.sign_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.factor_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.group_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.reads_group
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainReadout.jet_value
