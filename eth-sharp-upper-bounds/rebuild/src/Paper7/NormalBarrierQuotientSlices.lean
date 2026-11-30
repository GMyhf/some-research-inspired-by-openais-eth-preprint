import Paper7.NormalBarrierPeriods
import Paper7.NormalBarrierTraceMajority

/-! The largest restricted translation orbit detects a trace slice
surjective onto the *unknown* minimum quotient of the original function. -/

noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices LinearMap Finset
open scoped Classical BigOperators

def signature (C : X w → Bool) (T : X k →ₗ[F] X w) := (quotient C).comp T

theorem bit_eq {C : X w → Bool} {x y : X w} (eq : quotient C x=quotient C y) : C x=C y := by
  have h := congrFun (minimal_representation C) x
  have j := congrFun (minimal_representation C) y
  exact h.trans ((congrArg (quotientBit C) eq).trans j.symm)

theorem restricted_kernel (C : X w → Bool) (T : X k →ₗ[F] X w) :
    ker (signature C T)≤periods (C ∘ T) := by
  intro v h
  apply (true_period _ _).mpr
  intro x
  apply bit_eq (C:=C)
  change quotient C (T (x+v))=quotient C (T x)
  rw [map_add,map_add,show quotient C (T v)=0 from mem_ker.mp h,add_zero]

theorem full_kernel (C : X w → Bool) (T : X k →ₗ[F] X w)
    (onto : Function.Surjective (signature C T)) : periods (C ∘ T)=ker (signature C T) := by
  refine le_antisymm ?_ (restricted_kernel C T)
  intro v h
  have per := (true_period (C ∘ T) v).mp h
  have whole : T v∈periods C := by
    apply (true_period C _).mpr
    intro x
    obtain ⟨z,hz⟩ := onto (quotient C x)
    change quotient C (T z)=quotient C x at hz
    have eq : quotient C (x+T v)=quotient C (T (z+v)) := by simp only [map_add,hz]
    exact (bit_eq eq).trans ((per z).trans (bit_eq hz))
  have eq := (quotient_kernel C (T v) 0).mpr (by simpa using whole)
  exact mem_ker.mpr (eq.trans (map_zero _))

theorem score_le (C : X w → Bool) (T : X k →ₗ[F] X w) :
    dimension (C ∘ T)≤Module.finrank F (range (signature C T)) := by
  have bound := Submodule.finrank_mono (restricted_kernel C T)
  have h := (periods (C ∘ T)).finrank_quotient_add_finrank (R:=F)
  have rank := (signature C T).finrank_range_add_finrank_ker
  apply Nat.le_of_add_le_add_right (b:=Module.finrank F (ker (signature C T)))
  calc
    dimension (C ∘ T)+Module.finrank F (ker (signature C T))
        ≤dimension (C ∘ T)+Module.finrank F (periods (C ∘ T)) := Nat.add_le_add_left bound _
    _ = Module.finrank F (X k) := h
    _ = _ := rank.symm

theorem score_full (C : X w → Bool) (T : X k →ₗ[F] X w) :
    dimension (C ∘ T)=dimension C ↔ Function.Surjective (signature C T) := by
  constructor
  · intro same
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [Module.finrank_fin_fun]
    exact same.ge.trans (score_le C T)
  · intro onto
    have eq := full_kernel C T onto
    have rk := (signature C T).finrank_range_add_finrank_ker
    have whole := (periods (C ∘ T)).finrank_quotient_add_finrank (R:=F)
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,←eq] at rk
    unfold dimension at *
    omega

theorem score_cap (C : X w → Bool) (T : X k →ₗ[F] X w) : dimension (C ∘ T)≤dimension C := by
  have h := score_le C T
  have cap := Submodule.finrank_le (range (signature C T))
  rw [Module.finrank_fin_fun] at cap
  exact h.trans cap

def largest (score : B → ℕ) : B → List B → B
  | best,[] => best
  | best,b::bs => largest score (if score best<score b then b else best) bs

theorem largest_ge (score : B → ℕ) (start : B) (bs : List B) :
    score start≤score (largest score start bs) ∧ ∀b∈bs,score b≤score (largest score start bs) := by
  induction bs generalizing start with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons b bs ih =>
    let next := if score start<score b then b else start
    have h := ih next
    have here : score b≤score next ∧ score start≤score next := by
      dsimp [next]; split <;> omega
    exact ⟨here.2.trans h.1,fun x hx => by
      rcases List.mem_cons.mp hx with rfl | mem
      · exact here.1.trans h.1
      · exact h.2 x mem⟩

variable (K : Type) [Field K] [Fintype K] [Algebra F K]

def slice (A : X k ≃ₗ[F] K) (b : K) : X k →ₗ[F] X w := (probe K b).comp A.toLinearMap

def winning (A : X k ≃ₗ[F] K) (order : Fin (Fintype.card K) ≃ K) (C : X w → Bool) :=
  largest (fun b => dimension (C ∘ slice K A b)) 0 (List.ofFn order)

theorem winning_onto (A : X k ≃ₗ[F] K) (order : Fin (Fintype.card K) ≃ K) (C : X w → Bool)
    (hw : 0<w) (field : (2^(dimension C)-1)*(w-1)<Fintype.card K) :
    Function.Surjective (signature C (slice K A (winning K A order C))) := by
  obtain ⟨g,_,good⟩ := exists_mem_notMem_of_card_lt_card (t:=univ) (s:=bad K (quotient C)) (by
    rw [card_univ]; exact (bad_bound K (quotient C) (quotient_onto C) hw).trans_lt field)
  have onto : Function.Surjective (signature C (slice K A g)) := (slice_onto K (quotient C) g good).comp A.surjective
  have best := (largest_ge (fun b => dimension (C ∘ slice K A b)) 0 (List.ofFn order)).2 g
    (List.mem_ofFn.mpr (order.surjective g))
  apply (score_full C _).mp
  exact le_antisymm (score_cap C _) (((score_full C _).mpr onto).symm ▸ best)

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.winning_onto
