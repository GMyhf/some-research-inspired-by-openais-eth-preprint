import Paper7.CircuitBlocksSparseCSPSemantics

/-! Deduplicated predicate ports are in bijection with the distinct variable
names in the original scope. Every complete assignment of the occurring
variables gives exactly one assignment of all tree and subdivision edges. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.BlockEntry

def Shape.scopePorts (x:Shape) (j:Fin x.v) : x.tree.incidence (x.predicateBlock j) ≃ {i//i∈x.scope j} where
  toFun a:=⟨(x.port.symm a.val.1).val,(mem_scope x j _).mpr (predicate_hit x j a)⟩
  invFun:=x.pin j
  left_inv a:=by
    apply incidence_ext x _
    apply (@Sum.inl_injective (Fin x.w) (Fin x.g))
    have h (q:x.Port):signal x.owners x.program q=.inl (x.port.symm q).val:=by
      exact (congrArg (signal x.owners x.program) (x.port.apply_symm_apply q).symm).trans (signals x (x.port.symm q))
    exact (h _).symm.trans (pin_signal ..)
  right_inv i:=by
    apply Subtype.ext;apply (@Sum.inl_injective (Fin x.w) (Fin x.g))
    have v:=signals x (x.port.symm (x.pin j i).val.1)
    rw [x.port.apply_symm_apply] at v
    exact v.symm.trans (pin_signal ..)

theorem nullary (x:Shape) (f:Predicates x) (j:Fin x.v) (zero:x.scope j=[]) :
    Fintype.card (x.tree.incidence (x.predicateBlock j))=0 ∧
    ∀Y,x.table f (x.predicateBlock j) Y=((f j []).toNat:ℤ) := by
  have h:=predicate_arity x j;rw [zero,List.length_nil] at h
  refine ⟨Nat.eq_zero_of_le_zero h,?_⟩
  intro Y
  change x.table f (Fin.castAdd (x.w+1) j) Y = _
  simp only [Shape.table,Fin.addCases_left]
  have empty:(x.ordered j Y).length=0:=by simp only [Shape.ordered,List.length_map,List.length_attach,zero,List.length_nil]
  rw [List.length_eq_zero_iff.mp empty]

def Shape.StableEdges (x:Shape) (z:x.tree.Wire×Bool→Bool):Prop:=
  x.tree.Stable (fun u=>z (u,false)) ∧ ∀u,z (u,true)=z (u,false)

def Shape.extension (x:Shape) : {z:x.tree.Wire×Bool→Bool//x.StableEdges z} ≃ (x.UsedName→Bool) where
  toFun z:=fun i=>x.tree.root (fun u=>z.val (u,false)) (x.port i)
  invFun a:=by
    let f:=fun q:x.Port=>a (x.port.symm q)
    exact ⟨fun us=>x.tree.copy f us.1,((x.tree.consistent).symm f).property,fun _=>rfl⟩
  left_inv z:=by
    apply Subtype.ext;funext edge
    rcases edge with ⟨u,b⟩
    have same: (fun k=>z.val (k,false))=x.tree.copy (x.tree.root (fun k=>z.val (k,false))):=(x.tree.stable _).mp z.property.1
    have point:=congrFun same u
    change x.tree.root (fun k=>z.val (k,false)) (x.port (x.port.symm (x.tree.name u)))=z.val (u,b)
    rw [x.port.apply_symm_apply]
    cases b with | false=>exact point.symm | true=>exact point.symm.trans (z.property.2 u).symm
  right_inv a:=by funext i;change a (x.port.symm (x.port i))=a i;rw [x.port.symm_apply_apply]

theorem unique_extension (x:Shape) (a:x.UsedName→Bool) : ∃!z:{z:x.tree.Wire×Bool→Bool//x.StableEdges z},x.extension z=a :=
  ⟨x.extension.symm a,x.extension.apply_symm_apply _,fun _ eq=>x.extension.injective (eq.trans (x.extension.apply_symm_apply _).symm)⟩

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.unique_extension
#print axioms Paper7.CircuitBlocks.SparseCSP.nullary
