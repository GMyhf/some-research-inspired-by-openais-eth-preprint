import Paper7.DegreeThreePlaneAtlasDegreeLocal

/-! One incoming and one outgoing direction are possible at every
temporary atlas vertex. A directed contact first identifies its unique
chart, then its actual numbered primitive in that chart. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)
theorem one (s:Bool) (e f:Primitive T) (joint:e.endAt s=f.endAt s) (internal:temp T (e.endAt s)):e=f:=by
  have pe:piece T e=piece T f:=(owner T s e).symm.trans ((congrArg (panelAt T s) joint).trans (owner T s f))
  cases e <;>cases f <;>try (solve|cases pe)
  case var.var i x j y=>
    have ij:i=j:=Fin.rev_injective (Fin.ext (Panel.var.inj pe))
    subst j
    exact congrArg (Primitive.var i) (unique_var _ _ s x y (var_temp T i _ internal) ((lvar_inj T i) joint))
  case clause.clause c x d y=>
    have cd:c=d:=Fin.ext (Panel.clause.inj pe)
    subst d
    exact congrArg (Primitive.clause c) (unique_clause s x y (clause_temp T c _ internal) ((rclause_inj T c) joint))
  case swap.swap c x d y=>
    have cd:c=d:=Fin.ext (Panel.swap.inj pe)
    subst d
    exact congrArg (Primitive.swap c) (unique_swap s x y (swap_temp T c _ internal) ((swap_inj T c) joint))
  case rail.rail c r ok x d t ok' y=>
    have same:=Panel.rail.inj pe
    have cd:c=d:=Fin.ext same.1
    have rt:r=t:=Fin.ext same.2
    subst d;subst t
    exact congrArg (Primitive.rail c r ok) (unique_rail s x y ((rail_inj T c r) joint))
  case low.low x y=>
    have h:=bottom_inj T joint
    cases s
    · exact congrArg Primitive.low (Fin.succ_injective _ h)
    · exact congrArg Primitive.low (Fin.castSucc_injective _ h)
  case high.high x y=>
    have h:=top_inj T joint
    cases s
    · exact congrArg Primitive.high (Fin.succ_injective _ h)
    · exact congrArg Primitive.high (Fin.castSucc_injective _ h)

theorem incoming:Corridor.Incoming (Adj T) (temp T):=by
  rintro u hu v w ⟨e,a,b⟩ ⟨f,c,d⟩
  exact a.symm.trans ((congrArg Primitive.src (one T false e f (b.trans d.symm) (show temp T e.dst by rw [b];exact hu))).trans c)
theorem outgoing:Corridor.Outgoing (Adj T) (temp T):=by
  rintro u hu v w ⟨e,a,b⟩ ⟨f,c,d⟩
  exact b.symm.trans ((congrArg Primitive.dst (one T true e f (a.trans c.symm) (show temp T e.src by rw [a];exact hu))).trans d)
theorem original:Corridor.Incoming (Adj T) (temp T) ∧ Corridor.Outgoing (Adj T) (temp T):=⟨incoming T,outgoing T⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree.original
