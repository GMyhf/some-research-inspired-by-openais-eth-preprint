import Paper7.NormalBarrierDegree
import Paper7.FeatureMoments

/-! Exact quadratic backdoors for normalized square-free equations.
A high residual support cannot disappear on every branch: the
coefficient of that support is a genuine nonzero Boolean function
of the fixed variables. All restrictions are evaluated on the cube. -/

noncomputable section
namespace Paper7.QuadraticVerifier.Backdoor
open NormalBarrier Finset
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
abbrev K := ZMod 2

def branch (c:Finset V→K) (B z J:Finset V) : K :=
  if Disjoint J B then anf (fun D=>c (J∪D)) z else 0

omit [Fintype V] in
theorem actual_branch (c:Finset V→K) (B z X:Finset V) (hz:z⊆B) (sep:Disjoint X B) :
    anf (branch c B z) X=anf c (X∪z) := by
  calc
    _=∑J∈X.powerset,∑D∈z.powerset,c (J∪D) := by
      apply Finset.sum_congr rfl; intro J hJ
      simp [branch,Disjoint.mono_left (mem_powerset.mp hJ) sep,anf]
    _=_ := FeatureMoments.sum_powerset_union X z (Disjoint.mono_right hz sep) c

omit [Fintype V] in
theorem backdoor_iff (c:Finset V→K) (B:Finset V) :
    (∀z⊆B,degreeAtMost 2 (branch c B z)) ↔ ∀U,c U≠0→(U\B).card≤2 := by
  constructor
  · intro all U active
    by_contra large
    let J:=U\B
    let D:=U∩B
    have sep : Disjoint J B := Finset.sdiff_disjoint
    have union : J∪D=U := by ext i; simp only [J,D,mem_union,mem_sdiff,mem_inter]; tauto
    have gone:=anf_faithful (fun T=>c (J∪T)) D (fun z small=>by
      have zero:=all z (small.trans (inter_subset_right (s₁:=U))) J (by dsimp [J]; omega)
      simpa only [branch,if_pos sep] using zero)
    exact active (union ▸ gone)
  · intro all z hz J high
    by_cases sep:Disjoint J B
    · rw [branch,if_pos sep,anf]
      apply sum_eq_zero; intro D mem
      have small:D⊆B:=(mem_powerset.mp mem).trans hz
      have drop : (J∪D)\B=J := by
        ext i; simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨h,n⟩=>h.resolve_right (fun a=>n (small a)),fun h=>⟨Or.inl h,disjoint_left.mp sep h⟩⟩
      by_contra nz
      have lc:=all (J∪D) nz
      rw [drop] at lc; omega
    · simp [branch,sep]

def triples (supports:Finset (Finset V)) : Finset (Finset V) := supports.biUnion (powersetCard 3)
def hit (B:Finset V) (H:Finset (Finset V)) := ∀e∈H,¬Disjoint e B

omit [Fintype V] in
theorem hit_iff (supports:Finset (Finset V)) (B:Finset V) :
    hit B (triples supports) ↔ ∀U∈supports,(U\B).card≤2 := by
  constructor
  · intro all U hu
    by_contra high
    obtain ⟨e,sub,size⟩:=exists_subset_card_eq (s:=U\B) (n:=3) (by omega)
    have edge : e∈triples supports:=mem_biUnion.mpr ⟨U,hu,mem_powersetCard.mpr ⟨sub.trans sdiff_subset,size⟩⟩
    exact all e edge (Disjoint.mono_left sub sdiff_disjoint)
  · intro all e he sep
    obtain ⟨U,hu,mem⟩:=mem_biUnion.mp he
    obtain ⟨sub,size⟩:=mem_powersetCard.mp mem
    have keep:e⊆U\B:=fun i h=>mem_sdiff.mpr ⟨sub h,disjoint_left.mp sep h⟩
    have need:=card_le_card keep
    have ub:=all U hu
    omega

variable {T:Type} [Fintype T]
def supports (c:T→Finset V→K) := univ.biUnion (fun j=>univ.filter (fun U=>c j U≠0))

theorem complete (c:T→Finset V→K) (B:Finset V) :
    hit B (triples (supports c)) ↔ ∀j z,z⊆B→degreeAtMost 2 (branch (c j) B z) := by
  rw [hit_iff]
  constructor
  · intro h j
    apply (backdoor_iff (c j) B).mpr
    intro U nz
    exact h U (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,nz⟩⟩)
  · intro h U hu
    obtain ⟨j,_,mem⟩:=mem_biUnion.mp hu
    exact (backdoor_iff (c j) B).mp (h j) U (mem_filter.mp mem).2

omit [Fintype V] in
theorem triples_size (supports:Finset (Finset V)) :
    (triples supports).card≤∑U∈supports,U.card.choose 3 := by
  apply Finset.card_biUnion_le.trans_eq
  simp [Finset.card_powersetCard]

end Paper7.QuadraticVerifier.Backdoor

#print axioms Paper7.QuadraticVerifier.Backdoor.actual_branch
#print axioms Paper7.QuadraticVerifier.Backdoor.complete
