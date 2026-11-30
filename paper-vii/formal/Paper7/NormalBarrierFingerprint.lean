import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! Actual characteristic-two owner-weighted contraction. Every endpoint
keeps its original incident bit domain. A selected physical endpoint
owns each witness bit's weight; the underlying graph is reused verbatim. -/

namespace Paper7.NormalBarrier.Fingerprint
open scoped BigOperators
open MvPolynomial
attribute [local instance] Classical.propDecidable
variable {E S K:Type*} [Fintype E] [Fintype S] [DecidableEq S]

section Algebraic
variable [CommRing K] [DecidableEq K]

abbrev Local (endpt:E→Bool→S) (s:S) := (e:E)→(b:Bool)→endpt e b=s→Bool

def localBit (endpt:E→Bool→S) (y:E→Bool) (s:S) : Local endpt s := fun e _ _ => y e

structure Host (E S:Type*) (w:ℕ) where
  endpt : E→Bool→S
  table : (s:S)→Local endpt s→Bool
  wire : Fin w→E
  side : Fin w→Bool

def owner {w:ℕ} (H:Host E S w) (i:Fin w) := H.endpt (H.wire i) (H.side i)

def good {w:ℕ} (H:Host E S w) (y:E→Bool) := ∀s,H.table s (localBit H.endpt y s)=true

def label {w:ℕ} (H:Host E S w) (y:E→Bool) : Finset (Fin w) := Finset.univ.filter (fun i => y (H.wire i)=true)

noncomputable def entry {w:ℕ} (H:Host E S w) (z:Fin w→K) (s:S) (ports:Local H.endpt s) : K :=
  (if H.table s ports then 1 else 0)*∏i:(Finset.univ.filter (fun i => owner H i=s) : Finset (Fin w)),
    if ports (H.wire i) (H.side i) ((Finset.mem_filter.mp i.property).2) then z i else 1

noncomputable def contract {w:ℕ} (H:Host E S w) (z:Fin w→K) : K :=
  by classical exact ∑y:E→Bool,∏s,entry H z s (localBit H.endpt y s)

noncomputable def extensions {w:ℕ} (H:Host E S w) (A:Finset (Fin w)) : Finset (E→Bool) := by
  classical
  exact Finset.univ.filter (fun y => good H y ∧ label H y=A)

noncomputable def polynomial {w:ℕ} (W:Finset (Finset (Fin w))) : MvPolynomial (Fin w) K :=
  ∑A∈W,∏i∈A,X i

omit [Fintype E] [DecidableEq K] in
theorem weighted_assignment {w:ℕ} (H:Host E S w) (z:Fin w→K) (y:E→Bool) :
    (∏s,entry H z s (localBit H.endpt y s))=if good H y then (∏i∈label H y,z i) else 0 := by
  classical
  rw [show (∏s,entry H z s (localBit H.endpt y s))=(∏s,((if H.table s (localBit H.endpt y s) then 1 else 0):K))*
      (∏s,∏i:(Finset.univ.filter (fun i => owner H i=s) : Finset (Fin w)),if y (H.wire i) then z i else 1) by
        rw [←Finset.prod_mul_distrib]; rfl]
  rw [Fintype.prod_boole]
  have owned (s:S) : (∏i:(Finset.univ.filter (fun i => owner H i=s) : Finset (Fin w)),if y (H.wire i) then z i else 1)=
       ∏i∈Finset.univ.filter (fun i => owner H i=s),if y (H.wire i) then z i else 1 :=
    Finset.prod_coe_sort (Finset.univ.filter (fun i => owner H i=s)) (fun i => if y (H.wire i) then z i else 1)
  simp_rw [owned]
  rw [Finset.prod_fiberwise_of_maps_to (g := owner H) (fun _ _ => Finset.mem_univ _),←Finset.prod_filter]
  by_cases ok:good H y <;> simp [label,good] at ok ⊢

omit [DecidableEq K] in
theorem group_extensions {w:ℕ} (H:Host E S w) (z:Fin w→K) :
    contract H z=∑A:Finset (Fin w),((extensions H A).card:K)*∏i∈A,z i := by
  classical
  simp only [contract,weighted_assignment,←Finset.sum_filter]
  let live := Finset.univ.filter (good H)
  have own (y) (_:y∈live) : label H y∈(Finset.univ:Finset (Finset (Fin w))) := Finset.mem_univ _
  change (∑y∈live,∏i∈label H y,z i)=_
  rw [←Finset.sum_fiberwise_of_maps_to own]
  apply Finset.sum_congr rfl
  intro A _
  have fibers : live.filter (fun y => label H y=A)=extensions H A := by ext y; simp [live,extensions]
  rw [fibers]
  calc
    _ = ∑_y∈extensions H A,∏i∈A,z i := by
      apply Finset.sum_congr rfl
      intro y h; rw [(Finset.mem_filter.mp h).2.2]
    _ = _ := by simp

omit [DecidableEq K] in
theorem owner_fingerprint [CharP K 2] {w:ℕ} (H:Host E S w) (W:Finset (Finset (Fin w)))
    (evenOdd:∀A∈W,Odd (extensions H A).card) (reject:∀A∉W,(extensions H A).card=0) (z:Fin w→K) :
    contract H z=MvPolynomial.eval z (polynomial W) := by
  classical
  rw [group_extensions]
  simp only [polynomial,map_sum,map_prod,eval_X]
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun A => A∈W)]
  rw [show Finset.univ.filter (fun A => A∈W)=W by ext A; simp]
  have no : ∑A∈Finset.univ.filter (fun A => A∉W),((extensions H A).card:K)*∏i∈A,z i=0 := by
    apply Finset.sum_eq_zero
    intro A h; simp [reject A (Finset.mem_filter.mp h).2]
  rw [no,add_zero]
  apply Finset.sum_congr rfl
  intro A h
  obtain ⟨m,eq⟩ := evenOdd A h
  rw [eq]
  push_cast
  have two : (2:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 2
  simp [two,two_mul] at *

end Algebraic

section Field
variable [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem poly_nz {w:ℕ} (W:Finset (Finset (Fin w))) (some:W.Nonempty) : polynomial (K := K) W≠0 := by
  obtain ⟨A,ha,minimal⟩ := Finset.exists_min_image W Finset.card some
  let sample (i:Fin w) : K := if i∈A then 1 else 0
  have basis (T:Finset (Fin w)) : (∏i∈T,sample i)=if T⊆A then 1 else 0 := by
    unfold sample; rw [Finset.prod_boole]; rfl
  have one : MvPolynomial.eval sample (polynomial W)=1 := by
    simp only [polynomial,map_sum,map_prod,eval_X,basis]
    rw [Finset.sum_eq_single A]
    · simp
    · intro T ht neq
      rw [if_neg (fun ss => neq (Finset.eq_of_subset_of_card_le ss (minimal T ht)))]
    · exact fun miss => (miss ha).elim
  intro z; rw [z,map_zero] at one; exact zero_ne_one one

omit [DecidableEq K] in
theorem poly_degree {w:ℕ} (W:Finset (Finset (Fin w))) : (polynomial (K := K) W).totalDegree≤w := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro A _
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  simpa using Finset.card_le_univ A

noncomputable def bad {w:ℕ} (H:Host E S w) (grid:Finset K) :=
  (Fintype.piFinset (fun _:Fin w => grid)).filter (fun z => contract H z=0)

theorem failure_rate [CharP K 2] {w:ℕ} (H:Host E S w) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (reject:∀A∉W,(extensions H A).card=0) (grid:Finset K) :
    ((bad H grid).card:ℚ≥0)/(grid.card:ℚ≥0)^w ≤ (w:ℚ≥0)/grid.card := by
  have h := MvPolynomial.schwartz_zippel_totalDegree (poly_nz (K := K) W yes) grid
  have d := poly_degree (K := K) W
  unfold bad
  simp_rw [owner_fingerprint H W odd reject]
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast d) (by positivity))

omit [DecidableEq K] in
theorem single_good [CharP K 2] {w:ℕ} (H:Host E S w) (A:Finset (Fin w)) (one:Odd (extensions H A).card)
    (reject:∀B,B≠A→(extensions H B).card=0) (z:Fin w→K) (nonzero:∀i,z i≠0) : contract H z≠0 := by
  rw [owner_fingerprint H {A} (by simpa using one) (by simpa using reject),polynomial,Finset.sum_singleton,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using nonzero i

omit [DecidableEq K] in
theorem no_false_hit [CharP K 2] {w:ℕ} (H:Host E S w) (empty:∀A,(extensions H A).card=0) (z:Fin w→K) :
    contract H z=0 := by
  rw [owner_fingerprint H ∅ (by simp) (fun A _ => empty A),polynomial,Finset.sum_empty,map_zero]

theorem half_failure [CharP K 2] [Fintype K] {w:ℕ} (H:Host E S w) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (reject:∀A∉W,(extensions H A).card=0) (size:2*w+1≤Fintype.card K) :
    let grid := (Finset.univ:Finset K).erase 0
    ((bad H grid).card:ℚ≥0)/(grid.card:ℚ≥0)^w≤1/2 := by
  let grid := (Finset.univ:Finset K).erase 0
  have gc : grid.card=Fintype.card K-1 := by simp [grid]
  have pos : 0<grid.card := by rw [gc]; have two := Fintype.one_lt_card (α := K); omega
  have bound : 2*w≤grid.card := by rw [gc]; omega
  apply (failure_rate H W yes odd reject grid).trans
  rw [div_le_div_iff₀ (by exact_mod_cast pos : 0<(grid.card:ℚ≥0)) (by norm_num)]
  simpa [mul_comm] using (show (2:ℚ≥0)*w≤grid.card by exact_mod_cast bound)

end Field
end Paper7.NormalBarrier.Fingerprint

#print axioms Paper7.NormalBarrier.Fingerprint.owner_fingerprint
#print axioms Paper7.NormalBarrier.Fingerprint.failure_rate
#print axioms Paper7.NormalBarrier.Fingerprint.single_good

#print axioms Paper7.NormalBarrier.Fingerprint.half_failure
