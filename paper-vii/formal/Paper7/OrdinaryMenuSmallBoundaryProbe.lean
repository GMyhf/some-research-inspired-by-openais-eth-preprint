import Paper7.OrdinaryMenuFiniteRootAddresses
import Paper7.OrdinaryMenuBoundarySingleDigit
import Paper7.OrdinaryMenuPhysicalModulus

/-! The finite prefix for the positive-only packing uses its own original
vertex and edge counts. It evaluates the complete numerical ordinate
on that placement for every retained public field and eligible position. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Positive
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLagrange.Original
open CNFCloning NativeMesh PermissionModulusSchedule OrdinaryMenuDecode
open OrdinaryMenuPublic.Boundary.Literal
open scoped Classical

structure Legal (δ:ℕ) (p:Formula):Prop where
  pos:0<ar p
  scarce:∀i j,16*originalLoad p i j<Boundary.Literal.height_ p
  occurrence:∀v,Fintype.card (Fiber p.F v)≤δ

abbrev Sources (δ b:ℕ):={p:FiniteFormulas.Small b//Legal δ p.val}
def name {δ b:ℕ} (x:Sources δ b):Formula:=x.val.val
theorem name_injective (δ b:ℕ):Function.Injective (name (δ:=δ) (b:=b)):=fun _ _ t=>Subtype.ext (Subtype.ext t)
def device {δ b:ℕ} (x:Sources δ b) (d:Probe.Data) (t:FinitePrecision.Word (ar (name x)+1)):Physical:=
  ⟨name x,x.property.pos,x.property.scarce,d,t⟩
def geometry {δ b:ℕ} (x:Sources δ b):Physical:=device x ⟨1,1,1,0,Nat.two_pow_pos _⟩ 0
def clock {δ b:ℕ} (x:Sources δ b):ℕ:=Nat.clog 2 (geometry x).obj.v
def shape {δ b:ℕ} (x:Sources δ b):Shape:=
  ⟨2^clock x,(geometry x).obj.m,ar (name x),NativePrinted.levels (clock x) 0,(name x).n+1,
    (geometry x).obj.m/(4*2^ar (name x))⟩

abbrev Q (δ b:ℕ):=(x:Sources δ b)×(shape x).High
def sample {δ b:ℕ} (z:Q δ b):Physical.Bounded δ:=
  ⟨device z.1 ((shape z.1).data_ z.2) z.2.val.1.val,z.1.property.occurrence⟩
def ask {δ b:ℕ} (z:Q δ b):Physical.Bounded.Ask δ:=
  ⟨⟨sample z,⟨0,Nat.zero_lt_succ 0⟩,z.2.val.2.2.1⟩,z.2.val.2.2.2⟩
def value {δ b:ℕ} (z:Q δ b):Bool:=(ask z).answer

theorem numeric {δ b:ℕ} (z:Q δ b):
    (ask z).n.p=name z.1 ∧ (ask z).n.obj.v=(geometry z.1).obj.v ∧
      (ask z).n.obj.m=(geometry z.1).obj.m ∧ (ask z).n.d.s=2^clock z.1 ∧
      (ask z).n.d.i=z.2.val.2.1.val ∧ (ask z).n.t=z.2.val.1.val ∧
      (ask z).n.d.w=(shape z.1).width z.2.val.1 ∧
      (ask z).c.i=z.2.val.2.2.1 ∧ (ask z).digit=z.2.val.2.2.2:=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem modulus {δ b:ℕ} (x:Sources δ b) (nontrivial:2≤(geometry x).obj.v):
    degree (shape x).s=degree (geometry x).obj.v ∧
    PermissionModulusOriginal.number (shape x).s=PermissionModulusOriginal.number (geometry x).obj.v ∧
    PermissionModulusLift.lifted (shape x).s=PermissionModulusLift.lifted (geometry x).obj.v:=
  let same:=dyadic_degree nontrivial
  ⟨same,number_equal same,identical same⟩

#print axioms name_injective
#print axioms numeric
#print axioms modulus
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Positive
