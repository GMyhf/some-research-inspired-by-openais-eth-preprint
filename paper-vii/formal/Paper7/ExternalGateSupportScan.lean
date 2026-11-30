import Paper7.AlgebraWordANF
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A direct finite calculation of the gate's Möbius support. It queries
every submask of each output monomial, so the complete explicit transform
makes three choices per input bit. -/

namespace Paper7.ExternalPrice.GateScan

open Finset MaskRank SignalPrice
open scoped BigOperators

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Each submask requests the supplied exact truth bit and counts that
request once. The sum of truth bits takes place in the original F₂. -/
def row (f : Finset B → F₂) (a : Finset B) : F₂ × ℕ :=
  ∑ t ∈ a.powerset, (f t,1)

theorem row_value (f : Finset B → F₂) (a : Finset B) :
    (row f a).1 = Word.coefficient f a := by
  rw [row,Prod.fst_sum]
  change ∑ t ∈ a.powerset, f t = ∑ t : Finset B, (if t ⊆ a then (1:F₂) else 0) * f t
  have subsets : a.powerset = univ.filter (fun t : Finset B => t ⊆ a) := by ext t; simp
  rw [subsets,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : t ⊆ a <;> simp [h]

omit [Fintype B] [DecidableEq B] in
theorem row_queries (f : Finset B → F₂) (a : Finset B) : (row f a).2 = 2^a.card := by
  simp [row,Prod.snd_sum]

def entry (f : Finset B → F₂) : Finset B ↪ Finset B × (F₂ × ℕ) :=
  ⟨fun a => (a,row f a),fun _ _ h => congrArg Prod.fst h⟩

/-- Distinct monomial labels inject, so this map stores one row per mask. -/
def rows (f : Finset B → F₂) : Finset (Finset B × (F₂ × ℕ)) := univ.map (entry f)

def answer (storage : Finset (Finset B × (F₂ × ℕ))) : Finset (Finset B) :=
  (storage.filter (fun z => z.2.1 ≠ 0)).image Prod.fst

def queries (storage : Finset (Finset B × (F₂ × ℕ))) : ℕ :=
  ∑ z ∈ storage, z.2.2

theorem support (f : Finset B → F₂) : answer (rows f) = Word.support f := by
  ext a
  constructor
  · rintro h
    obtain ⟨z,hz,az⟩ := mem_image.mp h
    obtain ⟨inside,yes⟩ := mem_filter.mp hz
    obtain ⟨t,_,rfl⟩ := mem_map.mp inside
    change t = a at az
    subst a
    exact mem_filter.mpr ⟨mem_univ _,(row_value f t) ▸ yes⟩
  · intro h
    have active := (mem_filter.mp h).2
    exact mem_image.mpr ⟨entry f a,mem_filter.mpr ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,
      by change (row f a).1 ≠ 0; rwa [row_value]⟩,rfl⟩

omit [DecidableEq B] in
theorem full_queries (f : Finset B → F₂) : queries (rows f) = 3^(Fintype.card B) := by
  rw [queries,rows,sum_map]
  change ∑ a : Finset B, (row f a).2 = _
  simp_rw [row_queries]
  simpa using Fintype.sum_pow_mul_eq_add_pow B (2:ℕ) 1

variable {J : Type} [Fintype J] [DecidableEq J]
    (bits : J → Type) [∀ j,Fintype (bits j)] [∀ j,DecidableEq (bits j)]

def words (a : Finset (Sigma bits)) (j : J) : Finset (bits j) :=
  univ.filter fun b => (⟨j,b⟩ : Sigma bits) ∈ a

def gate (f : Word.Inputs bits → F₂) := rows (fun a => f (words bits a))

theorem original_support (f : Word.Inputs bits → F₂) : answer (gate bits f) = Word.gateSupport bits f :=
  support _

theorem original_queries (f : Word.Inputs bits → F₂) :
    queries (gate bits f) = 3^(Fintype.card (Sigma bits)) := full_queries _

#print axioms original_support
#print axioms original_queries

end Paper7.ExternalPrice.GateScan
