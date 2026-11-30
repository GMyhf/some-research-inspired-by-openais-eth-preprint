import Paper7.QuadraticVerifierBackdoorSearch
import Mathlib.Data.List.Lex

/-! Explicit sparse nonzero supports are the search input. The
algorithm never tests a Boolean cube to decide the branch property. -/
namespace Paper7.QuadraticVerifier.Backdoor
open Finset
open scoped BigOperators
variable {V T:Type} [LinearOrder V] [Fintype T]

def present (S:T→Finset (Finset V)) : Finset (Finset V) := univ.biUnion S
def coeff (S:T→Finset (Finset V)) (j:T) (U:Finset V) : K := if U∈S j then 1 else 0

theorem explicit_hit (S:T→Finset (Finset V)) (B:Finset V) :
    hit B (triples (present S)) ↔ ∀j z,z⊆B→NormalBarrier.degreeAtMost 2 (branch (coeff S j) B z) := by
  rw [hit_iff]
  constructor
  · intro h j
    apply (backdoor_iff (coeff S j) B).mpr
    intro U nonzero
    have mem:U∈S j:=by simpa [coeff] using nonzero
    exact h U (mem_biUnion.mpr ⟨j,mem_univ _,mem⟩)
  · intro h U mem
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp mem
    exact (backdoor_iff (coeff S j) B).mp (h j) U (by simp [coeff,hj])

def edgeList (S:T→Finset (Finset V)) : List (Finset V) :=
  (((triples (present S)).image fun e=>e.sort (·≤·)).sort (·≤·)).map List.toFinset

theorem edge_mem (S:T→Finset (Finset V)) (e:Finset V) : e∈edgeList S ↔ e∈triples (present S) := by
  simp only [edgeList,List.mem_map,mem_sort,mem_image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩
    rw [sort_toFinset] at eq; exact eq ▸ hu
  · intro h;exact ⟨e.sort (·≤·),⟨e,h,rfl⟩,sort_toFinset _ _⟩

theorem edge_hit (S:T→Finset (Finset V)) (B:Finset V) :
    valid (edgeList S) B ↔ hit B (triples (present S)) := by
  simp only [valid,edge_mem,hit,Finset.not_disjoint_iff]

theorem search_explicit (S:T→Finset (Finset V)) (permitted:Finset V) (b:ℕ) :
    let ans:=search permitted b (edgeList S)
    (ans.answer.isSome ↔ ∃B⊆permitted,B.card≤b ∧
       ∀j z,z⊆B→NormalBarrier.degreeAtMost 2 (branch (coeff S j) B z)) ∧
    ans.visits≤treeBudget b := by
  dsimp only
  constructor
  · rw [succeeds];simp only [feasible,edge_hit,explicit_hit]
  · apply work; intro e he
    obtain ⟨_,_,pos⟩:=mem_biUnion.mp ((edge_mem S e).mp he)
    exact (mem_powersetCard.mp pos).2.le

theorem geometric (b:ℕ) : 2*treeBudget b+1=3^(b+1) := by
  induction b with
  | zero=>rfl
  | succ b ih=>rw [treeBudget,pow_succ];omega

end Paper7.QuadraticVerifier.Backdoor
#print axioms Paper7.QuadraticVerifier.Backdoor.search_explicit
