import Paper7.MainUniformScopePlacement

/-! The actual copy directory supplies the original Packing used in
the replacement and restriction identities, including injective
positions for duplicate occurrences. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open MainLayout NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

structure Bounded extends Source where
  vars_le : ∀v,Fintype.card {i:Fin I // var i=v}≤b
  facs_le : ∀f,Fintype.card {i:Fin I // fac i=f}≤w
  bins : 2*(b+w)*(Fintype.card (Label (Fin Q) (Fin r)))^2≤I
  groups_le : 2*Q*r^2≤V

namespace Bounded
def input (c:Bounded):Input:=⟨c.toSource,c.pool_bound c.bins⟩
theorem facts (c:Bounded):
    (∀f,(∀i,c.fac i≠f)→∀t,c.fgroup f t=default) ∧
    (∀u,c.Size*multiplicity c.var c.fac c.vgroup c.fgroup u≤2*c.I) ∧
    (∀t g,c.r*Fintype.card {x:Fin c.V // c.vgroup x t=g}≤2*c.V):=by
  have v:c.vgroup=c.chosen.1:=funext (fun i=>funext (c.variable_group i))
  have f:c.fgroup=repair c.fac c.chosen.2:=funext (fun i=>funext (c.factor_group i))
  have sz:Fintype.card (Label (Fin c.Q) (Fin c.r))=c.Size:=(Fintype.card_congr c.code).trans (Fintype.card_fin _)
  rw [v,f,←sz]
  exact c.bounds c.vars_le c.facs_le c.bins c.groups_le

theorem size_pos (c:Bounded):0<c.Size:=Nat.mul_pos (Nat.pow_pos c.groups) (Nat.pow_pos c.groups)
theorem fits (c:Bounded) (i:Fin c.I):c.position i<c.copies:=
  (c.before_end i).trans_le ((Nat.le_div_iff_mul_le c.size_pos).mpr (by
    simpa only [Nat.mul_comm _ c.Size] using (facts c).2.1 (c.label i)))
theorem copies_pos (c:Bounded):0<c.copies:=(Nat.zero_le _).trans_lt (fits c ⟨0,c.sites⟩)

def packing (c:Bounded):Packing (Fin c.Q) (Fin c.r) (Fin c.V) (Fin c.I) (Fin c.F) (Fin c.copies) c.var c.fac where
  cells k u:=c.cell k.val (c.code u)
  place i:=(⟨c.position i,c.fits i⟩,c.label i)
  source i:=by rw [c.code_id];exact c.cell_self i
  varLabel:=c.vgroup
  facLabel:=c.fgroup
  coherent:=by
    intro k u v h t
    obtain ⟨i,p,vv⟩:=c.cell_match _ _ _ h
    have lbl:c.label i=u:=c.code.injective ((c.code_id i).trans p.2)
    rw [←lbl,←vv];rfl
  owns :=fun _ _=>rfl

theorem packed (c:Bounded):c.copies*c.Size≤2*c.I ∧ (∀t g,c.r*c.packing.size t g≤2*c.V) ∧
    (∀i,c.packing.cells (c.packing.place i).1 (c.packing.place i).2=some (c.var i)):=
  ⟨Nat.div_mul_le_self _ _,(facts c).2.2,c.packing.source⟩

end Bounded
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Bounded.fits
#print axioms Paper7.MainUniform.Scope.Bounded.packed
