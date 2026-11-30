import Paper7.OrdinaryMenuOrderedSurface
import Paper7.OrdinaryMenuSourceDirectory

/-! A single chronological occurrence list, the literal padded count, and
the same printed MAIN directory for every positive-permission assignment. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedCount
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuThreshold CNFCloning CopyCuts
open OrderedExtents OrderedSurface OrdinaryMenuCore.Padded OrdinaryMenuCore
open scoped Classical

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)

def core (a : CopyCuts.Port p.N p.k → Bool) : CNF (Fin p.n) :=
  OrderedSurface.Input.surface p (OrderedPopulation.positiveSigns p.d p.k a)

def formula (a : CopyCuts.Port p.N p.k → Bool) : CNF (Fin p.n ⊕ Fin k) :=
  host (core p a) fixed

def answer (a : CopyCuts.Port p.N p.k → Bool) : ℕ :=
  Nat.card (Model (formula p fixed a))

theorem count (a : CopyCuts.Port p.N p.k → Bool) :
    answer p fixed a = countCNF (0 : Fin p.N) a := by
  rw [answer,formula,value]
  have h := OrderedSurface.Input.models p (OrderedPopulation.positiveSigns p.d p.k a)
  change Nat.card (Model (core p a)) = _ at h
  rw [h,Nat.card_eq_fintype_card]
  exact OrderedPopulation.count p.d p.k a

theorem same_incidence (a : CopyCuts.Port p.N p.k → Bool) :
    OrdinaryPermissions.incidences (host p.F fixed) = OrdinaryPermissions.incidences (formula p fixed a) := by
  have eq := OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k a)
  have left_ : OrdinaryPermissions.incidences (rename (Sum.inl (β:=Fin k)) p.F) =
      OrdinaryPermissions.incidences (rename (Sum.inl (β:=Fin k)) (core p a)) := by
    have h := congrArg (List.map (List.map (Sum.inl (β:=Fin k)))) eq
    simpa only [core,OrdinaryPermissions.incidences,rename,List.map_map,Function.comp_def] using h
  simpa only [formula,host,joined,OrdinaryPermissions.incidences,List.map_append] using
    congrArg (fun rows => rows ++ OrdinaryPermissions.incidences
      (rename (Sum.inr (α:=Fin p.n)) (unitRows fixed))) left_

theorem directory (a : CopyCuts.Port p.N p.k → Bool) (u r b w : ℕ)
    (sites : 0 < (ids p.F fixed).n) (other : 0 < (ids (core p a) fixed).n)
    (groups : 0 < r) (positive : 0 < b+w) :
    (scope (u:=u) p.F fixed (Order.fin p.n) b w sites groups positive).raw =
      (scope (u:=u) (core p a) fixed (Order.fin p.n) b w other groups positive).raw ∧
    (scope (u:=u) p.F fixed (Order.fin p.n) b w sites groups positive).directory =
      (scope (u:=u) (core p a) fixed (Order.fin p.n) b w other groups positive).directory :=
  SameDirectory.printed p.F (core p a) fixed fixed (Order.fin p.n) u r b w
    sites other groups positive (same_incidence p fixed a)

end Paper7.OrdinaryMenuPublic.OrderedCount
#print axioms Paper7.OrdinaryMenuPublic.OrderedCount.count
#print axioms Paper7.OrdinaryMenuPublic.OrderedCount.same_incidence
#print axioms Paper7.OrdinaryMenuPublic.OrderedCount.directory
