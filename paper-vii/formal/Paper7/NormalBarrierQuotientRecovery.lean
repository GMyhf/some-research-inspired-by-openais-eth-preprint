import Paper7.NormalBarrierQuotientSlices

/-! Recover every original coordinate column by comparing translated
slice strings. The output quotient table is filled by searching
representatives in that same observed slice. -/

noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices LinearMap
open scoped Classical

def matched (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) (a : X k) :=
  ∀z,C (T (z+a))=C (T z+x)

theorem matched_iff (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (x : X w) (a : X k) : matched C T x a ↔ signature C T a=quotient C x := by
  constructor
  · intro agree
    have all (y : X w) : C (y+T a)=C (y+x) := by
      obtain ⟨z,hz⟩ := onto (quotient C y)
      change quotient C (T z)=quotient C y at hz
      have lhs : quotient C (y+T a)=quotient C (T (z+a)) := by simp only [map_add,hz]
      have rhs : quotient C (T z+x)=quotient C (y+x) := by simp only [map_add,hz]
      exact (bit_eq lhs).trans ((agree z).trans (bit_eq rhs))
    apply (quotient_kernel C _ _).mpr
    apply (true_period C _).mpr
    intro y
    have eq := all (y-x)
    rw [sub_add_cancel] at eq
    convert eq using 1; congr 1; abel
  · intro same z
    apply bit_eq (C:=C)
    change quotient C (T a)=quotient C x at same
    simp only [map_add,same]

def pickShift (C : X w → Bool) (T : X k →ₗ[F] X w)
    (order : Fin (Fintype.card (X k)) ≃ X k) (x : X w) : X k :=
  ((List.ofFn order).find? (fun a => decide (matched C T x a))).getD 0

theorem pickShift_correct (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (order : Fin (Fintype.card (X k)) ≃ X k) (x : X w) :
    signature C T (pickShift C T order x)=quotient C x := by
  unfold pickShift
  obtain ⟨a,hit⟩ := onto (quotient C x)
  cases eq : (List.ofFn order).find? (fun v => decide (matched C T x v)) with
  | none =>
    have h := List.find?_eq_none.mp eq a (List.mem_ofFn.mpr (order.surjective a))
    simp [(matched_iff C T onto x a).mpr hit] at h
  | some v =>
    have yes := List.find?_some eq
    exact (matched_iff C T onto x v).mp (by simpa using yes)

def coordinateLift (C : X w → Bool) (T : X k →ₗ[F] X w) (order : Fin (Fintype.card (X k)) ≃ X k) :
    X w →ₗ[F] X k :=
  (Pi.basisFun F (Fin w)).constr F (fun i => pickShift C T order (Pi.basisFun F (Fin w) i))

theorem coordinateLift_correct (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (order : Fin (Fintype.card (X k)) ≃ X k) :
    (signature C T).comp (coordinateLift C T order)=quotient C := by
  apply (Pi.basisFun F (Fin w)).ext
  intro i
  simpa only [coordinateLift,LinearMap.comp_apply,Module.Basis.constr_basis] using
    pickShift_correct C T onto order (Pi.basisFun F (Fin w) i)

def lookup (h : X k → Bool) (M : X k →ₗ[F] X d) (order : Fin (Fintype.card (X k)) ≃ X k) (y : X d) :=
  match (List.ofFn order).find? (fun a => decide (M a=y)) with
  | none => false
  | some a => h a

theorem lookup_correct (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) (a : X k) :
    lookup h (quotient h) order (quotient h a)=h a := by
  unfold lookup
  cases eq : (List.ofFn order).find? (fun v => decide (quotient h v=quotient h a)) with
  | none =>
    have z := List.find?_eq_none.mp eq a (List.mem_ofFn.mpr (order.surjective a))
    simp at z
  | some v =>
    have yes := List.find?_some eq
    exact bit_eq (by simpa using yes)

def recoveredMap (C : X w → Bool) (T : X k →ₗ[F] X w) (order : Fin (Fintype.card (X k)) ≃ X k) :=
  (quotient (C ∘ T)).comp (coordinateLift C T order)

theorem slice_recovers (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (order : Fin (Fintype.card (X k)) ≃ X k) :
    Function.Surjective (recoveredMap C T order) ∧
    ∀x,lookup (C ∘ T) (quotient (C ∘ T)) order (recoveredMap C T order x)=C x := by
  let lift := coordinateLift C T order
  have correct (x : X w) : signature C T (lift x)=quotient C x := DFunLike.congr_fun (coordinateLift_correct C T onto order) x
  constructor
  · intro y
    obtain ⟨z,hz⟩ := quotient_onto (C ∘ T) y
    refine ⟨T z,?_⟩
    change quotient (C ∘ T) (lift (T z))=y
    rw [←hz]
    apply (quotient_kernel _ _ _).mpr
    rw [full_kernel C T onto,mem_ker,map_sub,correct]
    exact sub_self _
  · intro x
    exact (lookup_correct (C ∘ T) order (lift x)).trans (bit_eq (correct x))

def table (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k)
    (outOrder : Fin (Fintype.card (X (dimension h))) ≃ X (dimension h)) :=
  List.ofFn (fun j => lookup h (quotient h) order (outOrder j))

theorem table_correct (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (order : Fin (Fintype.card (X k)) ≃ X k)
    (outOrder : Fin (Fintype.card (X (dimension (C ∘ T)))) ≃ X (dimension (C ∘ T))) :
    (table (C ∘ T) order outOrder).length=2^(dimension C) ∧
    ∀x,(table (C ∘ T) order outOrder)[(outOrder.symm (recoveredMap C T order x)).val]?=some (C x) := by
  constructor
  · simp only [table,List.length_ofFn,card_cube,(score_full C T).mpr onto]
  · intro x
    have bound := (outOrder.symm (recoveredMap C T order x)).isLt
    simpa [table,(slice_recovers C T onto order).2,card_cube] using bound

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.coordinateLift_correct
#print axioms Paper7.NormalBarrier.QuotientRecovery.table_correct
