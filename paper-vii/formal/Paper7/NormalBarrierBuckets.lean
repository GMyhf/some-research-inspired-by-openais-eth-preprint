import Paper7.NormalBarrierHistogram
import Paper7.NormalBarrierPrimes

/-! The observed odd-bucket count detects an injective modulus.  All
cardinality comparisons include potentially even nonempty fibers. -/

namespace Paper7.NormalBarrier.Isolation
open Fingerprint
variable {w:ℕ}
abbrev Witness (w:ℕ) := Finset (Fin w)

def residues (W:Finset (Witness w)) (p:ℕ) := W.image (fun A => code A%p)
def oddSet (W:Finset (Witness w)) (p:ℕ) :=
  (Finset.range p).filter (fun r => ((fiber W p r).card:Bit)≠0)

theorem odd_subset (W:Finset (Witness w)) (p:ℕ) : oddSet W p⊆residues W p := by
  intro r h
  have nz := (Finset.mem_filter.mp h).2
  have ne : (fiber W p r).Nonempty := by
    by_contra! empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty] at nz
    simp at nz
  obtain ⟨A,ha⟩ := ne
  exact Finset.mem_image.mpr ⟨A,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

theorem odd_card_le (W:Finset (Witness w)) (p:ℕ) : (oddSet W p).card≤W.card :=
  (Finset.card_le_card (odd_subset W p)).trans Finset.card_image_le

theorem injective_of_exact (W:Finset (Witness w)) (p:ℕ) (exactCard:(oddSet W p).card=W.card) :
    Set.InjOn (fun A:Witness w => code A%p) (W:Set (Witness w)) := by
  apply Finset.card_image_iff.mp
  exact Nat.le_antisymm Finset.card_image_le (exactCard ▸ Finset.card_le_card (odd_subset W p))

theorem singleton_fiber (W:Finset (Witness w)) (p:ℕ) (inj:Set.InjOn (fun A:Witness w => code A%p) (W:Set _))
    {A} (inW:A∈W) : fiber W p (code A%p)={A} := by
  ext B
  simp only [fiber,Finset.mem_filter,Finset.mem_singleton]
  exact ⟨fun h => inj h.1 inW h.2,fun eq => by subst B; exact ⟨inW,rfl⟩⟩

theorem all_odd_of_separated (W:Finset (Witness w)) {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w => code A%p) (W:Set _)) :
    oddSet W p=residues W p := by
  refine Finset.Subset.antisymm (odd_subset W p) ?_
  intro r h
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),by simp [singleton_fiber W p inj ha]⟩

theorem some_exact (W:Finset (Witness w)) (t:ℕ) (bound:W.card≤t) :
    ∃p∈primes (cap (w*t.choose 2+1)),(oddSet W p).card=W.card := by
  let S := W.image code
  obtain ⟨p,hp,sep⟩ := separating_prime w t S (Finset.card_image_le.trans bound) (by
    intro x hx; obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx; exact code_lt A)
  have pos := (Finset.mem_filter.mp hp).2.pos
  have inj : Set.InjOn (fun A:Witness w => code A%p) (W:Set _) := fun A ha B hb h =>
    code_injective w (sep (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) h)
  refine ⟨p,hp,?_⟩
  rw [all_odd_of_separated W pos inj]
  exact Finset.card_image_iff.mpr inj

noncomputable def observed {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] (H:Host E S w) (p:ℕ) :=
  (Finset.range p).filter (fun r => fold (rootVector H p) p r≠0)

theorem observed_eq {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] (H:Host E S w) (W:Finset (Witness w))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) {p:ℕ} (pos:0<p) :
    observed H p=oddSet W p := by simp only [observed,oddSet,root_bucket H W odd no pos]

end Paper7.NormalBarrier.Isolation

#print axioms Paper7.NormalBarrier.Isolation.some_exact
#print axioms Paper7.NormalBarrier.Isolation.injective_of_exact
