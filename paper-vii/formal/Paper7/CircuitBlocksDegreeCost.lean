import Paper7.CircuitBlocksSparseGate
import Mathlib.Data.Nat.Choose.Bounds

/-! The true gate product of two checked inputs builds a bounded list
of quartic support unions. Its normalization is independent of the
size of the Boolean cube. -/

namespace Paper7.CircuitBlocks.Certificate
open QuadraticVerifier BackdoorCount SelectedDegrees
open scoped BigOperators

def pool (d k : ℕ) : Finset (Support d) := (Finset.range (k+1)).biUnion
  (fun r => (Finset.univ : Finset (Fin d)).powersetCard r)

theorem pool_card (d k : ℕ) : (pool d k).card=∑r∈Finset.range (k+1),d.choose r := by
  rw [pool,Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ neq
    change Disjoint ((Finset.univ : Finset (Fin d)).powersetCard i) (Finset.univ.powersetCard j)
    rw [Finset.disjoint_left]
    intro u left right
    exact neq ((Finset.mem_powersetCard.mp left).2.symm.trans (Finset.mem_powersetCard.mp right).2)

theorem length_bound (p : Terms d) (distinct : p.Nodup) (small : Small p 2) :
    p.length≤1+d+d^2 := by
  have inc : p.toFinset⊆pool d 2 := by
    intro u hu
    have cap := small u (List.mem_toFinset.mp hu)
    exact Finset.mem_biUnion.mpr ⟨u.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  have le := Finset.card_le_card inc
  rw [List.toFinset_card_of_nodup distinct,pool_card] at le
  simp [Finset.sum_range_succ] at le
  have ch := Nat.choose_le_pow d 2
  omega

theorem scaled_mem (a : F) (p : Terms d) (u : Support d) (h : u∈scaled a p) : u∈p := by
  unfold scaled at h
  split at h
  · contradiction
  · exact h

theorem quartic (op : Bool→Bool→Bool) (p q : Terms d) (sp : Small p 2) (sq : Small q 2) :
    Small (gate op p q) 4 := by
  intro u hu
  have used := collect_subset (products op p q) u hu
  simp only [products,List.mem_append] at used
  rcases used with ((h|h)|h)|h
  · have z := scaled_mem _ _ _ h
    simp only [List.mem_singleton] at z
    simp [z]
  · exact (sp u (scaled_mem _ _ _ h)).trans (by decide)
  · exact (sq u (scaled_mem _ _ _ h)).trans (by decide)
  · obtain ⟨v,hv,member⟩ := List.mem_flatMap.mp (scaled_mem _ _ _ h)
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (sp v hv) (sq w hw))

theorem multiplication_width (op : Bool→Bool→Bool) (p q : Terms d) (dp : p.Nodup) (dq : q.Nodup)
    (sp : Small p 2) (sq : Small q 2) :
    (products op p q).length≤(2+d+d^2)^2 := by
  let M := 1+d+d^2
  have lp : p.length≤M := length_bound p dp sp
  have lq : q.length≤M := length_bound q dq sq
  have bound := raw_length op p q
  have mult := Nat.mul_le_mul lp lq
  calc
    _ ≤ 1+M+M+M*M := by omega
    _ = (2+d+d^2)^2 := by dsimp [M]; ring

end Paper7.CircuitBlocks.Certificate
#print axioms Paper7.CircuitBlocks.Certificate.multiplication_width
#print axioms Paper7.CircuitBlocks.Certificate.quartic
