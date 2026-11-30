import Paper7.AlgebraClonedSignLocal

/-! In the actual occurrence-cloned permission formula, a varying pin
occurs only at its unique original unit clause. -/
namespace Paper7.PermissionCloneLocal
open DefinitionalCNF OrdinaryPermissions FixedClause CNFCloning HCPermissions PinOwners
open scoped Classical

variable {V I J : Type} [Fintype V] [Fintype I]
  (F : CNF V) (q : I → V) (w seed : I → Bool)
  (base : Signs (add F q w seed))
  (O : Fin (graph (add F q w seed) base).length → J) (g : J)

noncomputable def pinOwner (i : I) : J :=
  O (ClonedSignLocal.oldClause (add F q w seed) base (PinOwners.pin F q w seed i))

theorem source_equal (s z : I → Bool)
    (same : ∀ i, pinOwner F q w seed base O i=g → s i=z i)
    (p : Position (add F q w seed))
    (owned : O (ClonedSignLocal.oldClause (add F q w seed) base p.1)=g) :
    atPos (add F q w seed) s p=atPos (add F q w seed) z p := by
  change shade s _ ((add F q w seed)[p.1].get p.2) =
    shade z _ ((add F q w seed)[p.1].get p.2)
  rw [shade_at,shade_at]
  cases h : unary ((add F q w seed)[p.1]) with
  | none => rfl
  | some i =>
    change s i=z i
    apply same i
    have atpin : p.1=PinOwners.pin F q w seed i := (located F q w seed i p.1).mp h
    simpa only [pinOwner,←atpin] using owned

theorem cloned_equal (s z : I → Bool)
    (u v : Signs (graph (add F q w seed) base))
    (hu : repaint (graph (add F q w seed) base) u=graph (add F q w seed) (atPos _ s))
    (hv : repaint (graph (add F q w seed) base) v=graph (add F q w seed) (atPos _ z))
    (same : ∀ i, pinOwner F q w seed base O i=g → s i=z i)
    (p : Position (graph (add F q w seed) base)) (owned : O p.1=g) : u p=v p :=
  ClonedSignLocal.owned_equal (add F q w seed) base (atPos _ s) (atPos _ z) u v hu hv O g
    (source_equal F q w seed base O g s z same) p owned

#print axioms source_equal
#print axioms cloned_equal
end Paper7.PermissionCloneLocal
