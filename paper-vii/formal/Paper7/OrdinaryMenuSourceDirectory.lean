import Paper7.OrdinaryMenuPaddedMainSource
import Paper7.OrdinaryMenuScopeRows

/-! Equality of the literal incidence lists determines the exact scope
source and the corresponding bank of chosen groups. The layout uses the
specified variable order and the original dependent occurrence order. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.SameDirectory
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic MainUniform
open scoped Classical BigOperators

def Rows.source {X : Type} (t : Rows X) (w : Order X) (u r b a : ℕ)
    (sites : 0<t.order.n) (groups : 0<r) (positive : 0<b+a) : Scope.Source where
  V := w.n
  F := t.m
  I := t.order.n
  Q := u+1
  r := r
  b := b
  w := a
  sites := sites
  nodes := Nat.succ_pos _
  groups := groups
  degree_ := positive
  var i := w.name.symm (t.value (t.order.name i).1 (t.order.name i).2)
  fac i := (t.order.name i).1

theorem Rows.same {X : Type} {A B : Rows X} (h : A=B) (w : Order X) (u r b a : ℕ)
    (s₁ : 0<A.order.n) (s₂ : 0<B.order.n) (groups : 0<r) (positive : 0<b+a) :
    A.source w u r b a s₁ groups positive=B.source w u r b a s₂ groups positive := by
  cases h
  rfl

#print axioms Rows.same

attribute [local irreducible] Padded.host Order.sig Scope.Source.raw Scope.Source.directory

private theorem scope_rows {X : Type} {k : ℕ} (F : CNF X) (s : Fin k→Bool)
    (w : Order X) (u r b a : ℕ) (sites : 0<(Padded.ids F s).n)
    (groups : 0<r) (positive : 0<b+a) :
    Padded.scope (u:=u) F s w b a sites groups positive=
      (Rows.ofForm (Padded.host F s)).source (Padded.vars (k:=k) w) u r b a sites groups positive := by
  rfl

#print axioms scope_rows

variable {X : Type} {k : ℕ} (F G : CNF X) (s t : Fin k→Bool) (w : Order X) (u r b a : ℕ)
    (left : 0<(Padded.ids F s).n) (right : 0<(Padded.ids G t).n) (groups : 0<r) (positive : 0<b+a)

local notation "src₁" => Padded.scope (u:=u) F s w b a left groups positive
local notation "src₂" => Padded.scope (u:=u) G t w b a right groups positive

theorem scope (h : incidences (Padded.host F s)=incidences (Padded.host G t)) : src₁=src₂ := by
  have equal : Rows.ofForm (Padded.host F s)=Rows.ofForm (Padded.host G t) :=
    Rows.unique ((Rows.frm (Padded.host F s)).trans (h.trans (Rows.frm (Padded.host G t)).symm))
  rw [scope_rows,scope_rows]
  exact Rows.same (A:=Rows.ofForm (Padded.host F s)) (B:=Rows.ofForm (Padded.host G t))
    equal (Padded.vars (k:=k) w) u r b a left right groups positive

#print axioms scope

theorem printed (h : incidences (Padded.host F s)=incidences (Padded.host G t)) :
    (src₁).raw=(src₂).raw ∧ (src₁).directory=(src₂).directory := by
  have same := scope F G s t w u r b a left right groups positive h
  exact ⟨congrArg Scope.Source.raw same,congrArg Scope.Source.directory same⟩

end Paper7.OrdinaryMenuCore.SameDirectory
#print axioms Paper7.OrdinaryMenuCore.SameDirectory.scope
#print axioms Paper7.OrdinaryMenuCore.SameDirectory.printed
