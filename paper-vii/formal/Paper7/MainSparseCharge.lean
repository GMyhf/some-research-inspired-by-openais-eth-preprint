import Paper7.MainSparseMarked
import Mathlib.Tactic.Ring

/-! Charges for live and deleted marked clauses. A lost marked width-j
clause is charged to a genuinely new surviving strict subset. The earlier
marked-degree invariant bounds the multiplicity of each such charge. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

def level (F:Form V) (j:ℕ) := (F.filter (fun C => C.card=j)).card

theorem live_bound [Fintype V] {B:Form V} {M k:ℕ} (marks:boundedMarks B M k)
    (j:ℕ) (narrow:j+1<k) : level B (j+1)≤4*Fintype.card V*M^j := by
  let U := B.filter (fun C => C.card=j+1)
  have cover : U⊆Finset.univ.biUnion (fun l:Lit V => selected B (j+1) {l}) := by
    intro C member
    obtain ⟨mem,sz⟩ := Finset.mem_filter.mp member
    obtain ⟨l,inc⟩ := Finset.card_pos.mp (by omega : 0<C.card)
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨mem,sz,Finset.singleton_subset_iff.mpr inc⟩⟩
  have each (l:Lit V) : degree B (j+1) {l}≤2*M^j := by
    by_cases z:j=0
    · subst j; simpa using (singleton_degree B l).trans (by decide : 1≤2)
    · have h := marks (j+1) narrow {l} (Finset.singleton_nonempty _) (by simp; omega)
      simpa using h.le
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑_l:Lit V,2*M^j := Finset.sum_le_sum (fun l _ => each l)
    _ = _ := by simp [Lit,Fintype.card_prod]; ring

theorem loss_bound {F B:Form V} (anti:antichain F) (old:B⊆F) {M k:ℕ} (marks:boundedMarks B M k)
    {p:Candidate V} (opt:Optimal F M p) (s:Bool) (j:ℕ) (narrow:j+1<k) :
    level (B\child F p s) (j+1)≤
      ∑i∈Finset.range j,2*M^(j-i)*level (inserted F p s) (i+1) := by
  let new := inserted F p s
  let small := new.filter (fun E => E.card<j+1)
  let lost := (B\child F p s).filter (fun C => C.card=j+1)
  have cover : lost⊆small.biUnion (fun E => selected B (j+1) E) := by
    intro C member
    obtain ⟨was,width⟩ := Finset.mem_filter.mp member
    obtain ⟨inB,gone⟩ := Finset.mem_sdiff.mp was
    obtain ⟨E,added,lt⟩ := deletion_witness anti p s (old inB) gone
    have smaller := Finset.card_lt_card lt
    exact Finset.mem_biUnion.mpr ⟨E,Finset.mem_filter.mpr ⟨added,width ▸ smaller⟩,
      Finset.mem_filter.mpr ⟨inB,width,lt.1⟩⟩
  have admissible (E:Cl V) (hit:E∈small) : E.card-1∈Finset.range j := by
    have pos := (insertion_width opt.valid s (Finset.mem_filter.mp hit).1).1
    have lt := (Finset.mem_filter.mp hit).2
    exact Finset.mem_range.mpr (by omega)
  have fiber (i:ℕ) (hi:i∈Finset.range j) :
      small.filter (fun E => E.card-1=i)=new.filter (fun E => E.card=i+1) := by
    ext E
    simp only [small,Finset.mem_filter]
    constructor
    · rintro ⟨⟨e,_⟩,w⟩
      have nz := (insertion_width opt.valid s e).1
      exact ⟨e,by omega⟩
    · rintro ⟨e,sz⟩
      have less := Finset.mem_range.mp hi
      exact ⟨⟨e,by omega⟩,by omega⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑E∈small,2*M^(j-(E.card-1)) := Finset.sum_le_sum (fun E he => by
      obtain ⟨ins,sm⟩ := Finset.mem_filter.mp he
      have e0 := (insertion_width opt.valid s ins).1
      have h := marks (j+1) narrow E (Finset.card_pos.mp e0) sm
      simpa only [show j-(E.card-1)=j+1-E.card by omega] using h.le)
    _ = ∑i∈Finset.range j,∑E∈small.filter (fun E => E.card-1=i),2*M^(j-(E.card-1)) :=
      (Finset.sum_fiberwise_of_maps_to (g := fun E:Cl V => E.card-1) admissible _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        _ = ∑_E∈small.filter (fun E => E.card-1=i),2*M^(j-i) :=
          Finset.sum_congr rfl (fun E hE => by rw [(Finset.mem_filter.mp hE).2])
        _ = _ := by rw [fiber i hi]; simp [level,new,Nat.mul_comm]

theorem mark_balance {F B:Form V} (sub:B⊆F) (p:Candidate V) (s:Bool) (j:ℕ) :
    level (marksAfter F B p s) j+level (B\child F p s) j =
    level B j+level (inserted F p s) j := by
  classical
  let next := child F p s
  let fresh := inserted F p s
  let kept := (B∩next).filter (fun C => C.card=j)
  let gone := (B\next).filter (fun C => C.card=j)
  let added := fresh.filter (fun C => C.card=j)
  have diss : Disjoint kept added := Finset.disjoint_left.mpr (fun C hk ha =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 (sub (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).1))
  have disjoin : Disjoint kept gone := Finset.disjoint_left.mpr (fun C hk hg =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).2)
  have origin : B.filter (fun C => C.card=j)=kept∪gone := by
    ext C
    simp only [kept,gone,Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have current : (marksAfter F B p s).filter (fun C => C.card=j)=kept∪added := Finset.filter_union _ _ _
  change ((marksAfter F B p s).filter _).card+gone.card=(B.filter _).card+added.card
  rw [origin,current,Finset.card_union_of_disjoint diss,Finset.card_union_of_disjoint disjoin]
  omega

end Paper7.MainSparse

#print axioms Paper7.MainSparse.loss_bound
#print axioms Paper7.MainSparse.mark_balance
