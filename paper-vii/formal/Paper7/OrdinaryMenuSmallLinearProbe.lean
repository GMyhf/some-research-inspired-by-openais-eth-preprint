import Paper7.OrdinaryMenuFiniteRootAddresses
import Paper7.OrdinaryMenuSingleDigit
import Paper7.OrdinaryMenuPhysicalModulus

/-! A small signed packing uses the same full physical-probe evaluation
as a large packing. The input to its clock is the actual number of
ordinary records in this very marked clause graph. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Linear
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsSchedule NativeDfsLagrange.Original
open CNFCloning NativeMesh PermissionModulusSchedule OrdinaryMenuDecode
open scoped Classical

structure Legal (δ:ℕ) (p:Formula):Prop where
  pos:0<ar p
  room:∀i j,SourceFilling.adjust (originalLoad p i j)≤baseHeight p
  occurrence:∀v,Fintype.card (Fiber p.F v)≤δ

abbrev Sources (δ b:ℕ):={p:FiniteFormulas.Small b//Legal δ p.val}
def name {δ b:ℕ} (x:Sources δ b):Formula:=x.val.val
theorem name_injective (δ b:ℕ):Function.Injective (name (δ:=δ) (b:=b)):=fun _ _ same=>Subtype.ext (Subtype.ext same)
def layout {δ b:ℕ} (x:Sources δ b):Layout:=⟨name x,x.property.pos,x.property.room⟩
def clock {δ b:ℕ} (x:Sources δ b):ℕ:=Nat.clog 2 (layout x).variables_
def shape {δ b:ℕ} (x:Sources δ b):Shape:=
  ⟨2^clock x,(layout x).M,(layout x).a,NativePrinted.levels (clock x) 0,(name x).n+1,(layout x).M/16⟩

abbrev Q (δ b:ℕ):=(x:Sources δ b)×(shape x).High
def sample {δ b:ℕ} (z:Q δ b):Layout.Native.Bounded δ:=
  ⟨⟨layout z.1,(shape z.1).data_ z.2,z.2.val.1.val⟩,z.1.property.occurrence⟩
def ask {δ b:ℕ} (z:Q δ b):Layout.Native.Bounded.Ask δ:=
  ⟨⟨sample z,⟨0,Nat.zero_lt_succ 0⟩,z.2.val.2.2.1⟩,z.2.val.2.2.2⟩
def value {δ b:ℕ} (z:Q δ b):Bool:=(ask z).answer

theorem numeric {δ b:ℕ} (z:Q δ b):
    (ask z).n.l=layout z.1 ∧ (ask z).n.d.s=2^clock z.1 ∧
      (ask z).n.d.i=z.2.val.2.1.val ∧ (ask z).n.t=z.2.val.1.val ∧
      (ask z).n.d.w=(shape z.1).width z.2.val.1 ∧
      (ask z).c.i=z.2.val.2.2.1 ∧ (ask z).digit=z.2.val.2.2.2:=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem modulus {δ b:ℕ} (x:Sources δ b) (nontrivial:2≤(layout x).variables_):
    degree (shape x).s=degree (layout x).variables_ ∧
    PermissionModulusOriginal.number (shape x).s=PermissionModulusOriginal.number (layout x).variables_ ∧
    PermissionModulusLift.lifted (shape x).s=PermissionModulusLift.lifted (layout x).variables_:=
  let same:=dyadic_degree nontrivial
  ⟨same,number_equal same,identical same⟩

#print axioms name_injective
#print axioms numeric
#print axioms modulus
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Linear
