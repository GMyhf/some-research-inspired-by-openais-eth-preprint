import Paper7.MainVisitBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Log

/-! Literal scan lower bounds for MAIN and the full 64-way child tree
of Appendix D. Child edge sets are the actual retained old endpoint
ports, represented by their injection into the balanced padded slots. -/

namespace Paper7.NativeVisits

open MainGroups MainScan MainMeasurements Finset
open scoped BigOperators

private theorem maxSize {G : Type} [Fintype G] [Nonempty G] (f : G→ℕ) :
    ∃g,(∑i,f i)≤Fintype.card G*f g := by
  classical
  obtain ⟨g,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨g,?_⟩
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i hi => h i hi))

/-- The all-zero measurement word is found in every group. The real
second scan therefore visits the whole cube of each group. -/
theorem main_lower {V F R : Type} [Fintype V] [DecidableEq V] [CommSemiring R]
    (L : Layout V F) (nonempty : 0<L.ng) (allowed : ∀g,Finset (Finset (Fin (L.size g))))
    (f : Fin L.ng→layoutBits L→R) :
    ∃g,Fintype.card V≤L.ng*L.size g ∧
      2^(L.size g)≤(tupleScan L.order (measure L.C L.D L.norm) allowed f (fun i => measure L.C L.D L.norm i ∅)).2 := by
  classical
  letI : NeZero L.ng := ⟨nonempty.ne'⟩
  obtain ⟨g,hm⟩ := maxSize L.size
  have cardv := Fintype.card_congr L.coords
  simp only [Fintype.card_sigma,Fintype.card_fin] at cardv hm
  refine ⟨g,cardv ▸ hm,?_⟩
  unfold tupleScan
  dsimp only
  split
  · simp only [second,accumulate_cost,rows_length,Fintype.card_finset,Fintype.card_fin]
    exact le_trans (single_le_sum (fun i _ => Nat.zero_le (2^L.size i)) (mem_univ g)) (Nat.le_add_left _ _)
  · rename_i h; exfalso; apply h; intro i
    rw [first,search_result,List.find?_isSome]
    exact ⟨∅,(L.order i).complete _,by simp⟩

theorem main_ceiling {V F R : Type} [Fintype V] [DecidableEq V] [CommSemiring R]
    (L : Layout V F) (nonempty : 0<L.ng) (allowed : ∀g,Finset (Finset (Fin (L.size g))))
    (f : Fin L.ng→layoutBits L→R) :
    2^((Fintype.card V+L.ng-1)/L.ng)≤
      (tupleScan L.order (measure L.C L.D L.norm) allowed f (fun i => measure L.C L.D L.norm i ∅)).2 := by
  obtain ⟨g,hs,hv⟩ := main_lower L nonempty allowed f
  apply le_trans _ hv
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul nonempty).mpr
  rw [Nat.succ_mul,Nat.mul_comm (L.size g)]; omega

structure Packed (M : ℕ) where
  slots : ℕ
  row : Fin M ↪ Fin 64 × Fin slots
  col : Fin M ↪ Fin 64 × Fin slots
  capacity : 64*slots≤3*M

def fiber {M c : ℕ} (f : Fin M ↪ Fin 64 × Fin c) (g : Fin 64) := univ.filter (fun i => (f i).1=g)

abbrev Child {M : ℕ} (P : Packed M) (g : Fin 64) := ↥(fiber P.row g) ⊕ ↥(fiber P.col g)

def wires {M : ℕ} (P : Packed M) (g : Fin 64) := Fintype.card (Child P g)

theorem total {M : ℕ} (P : Packed M) : ∑g,wires P g=2*M := by
  have H (f : Fin M ↪ Fin 64 × Fin P.slots) : ∑g,(fiber f g).card=M := by
    simpa [fiber] using (sum_card_fiberwise_eq_card_filter (univ:Finset (Fin M)) (univ:Finset (Fin 64)) (fun i => (f i).1))
  simp only [wires,Child,Fintype.card_sum,Fintype.card_coe,sum_add_distrib,H]; omega

private theorem fiber_bound {M c : ℕ} (f : Fin M ↪ Fin 64 × Fin c) (g : Fin 64) : (fiber f g).card≤c := by
  let s : ↥(fiber f g)→Fin c := fun i => (f i.val).2
  have h : Function.Injective s := by
    intro a b he; apply Subtype.ext; apply f.injective; apply Prod.ext
    · exact (mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm
    · exact he
  simpa using Fintype.card_le_of_injective s h

theorem small {M : ℕ} (P : Packed M) (hM : 0<M) (g : Fin 64) : 8*wires P g<M := by
  have a := fiber_bound P.row g
  have b := fiber_bound P.col g
  have c := P.capacity
  simp only [wires,Child,Fintype.card_sum,Fintype.card_coe]; omega

theorem large {M : ℕ} (P : Packed M) : ∃g,M≤32*wires P g := by
  obtain ⟨g,hg⟩ := maxSize (wires P)
  rw [total,Fintype.card_fin] at hg
  exact ⟨g,by omega⟩

/-- The menu can differ at every active call. Its first entry represents
any selected retained node, probe and the admissible zero mode tuple. -/
inductive Run (H : ℕ) : ℕ→Type
  | leaf {M : ℕ} (stop : M≤H) : Run H M
  | active {M : ℕ} (on : H<M) (menu : ℕ) (layout : Fin (menu+1)→Packed M)
      (children : (t : Fin (menu+1))→(g : Fin 64)→Run H (wires (layout t) g)) : Run H M

def visits {H M : ℕ} : Run H M→ℕ
  | .leaf _ => Fintype.card (Fin M→Bool)
  | .active _ _ _ next => ∑t,∑g,visits (next t g)

def leafWidths {H M : ℕ} : Run H M→Set ℕ
  | .leaf _ => {M}
  | .active _ _ _ children => {w | ∃t g,w∈leafWidths (children t g)}

private theorem stopped {H M : ℕ} (u : Run H M) (h : M≤H) :
    M∈leafWidths u ∧ visits u=2^M := by
  cases u with
  | leaf => simp [visits,leafWidths]
  | active on => omega

/-- A genuine descendant leaf of the full run has more than H/32 wires.
Its Boolean cube is included in the actual direct-evaluation visits. -/
theorem direct_leaf {H M : ℕ} (u : Run H M) (active : H<M) :
    ∃w,w∈leafWidths u ∧ H<32*w ∧ w≤H ∧ 2^w≤visits u := by
  induction u with
  | leaf stop => omega
  | @active M on menu L kids ih =>
    obtain ⟨g,hg⟩ := large (L 0)
    have inc : visits (kids 0 g)≤visits (.active on menu L kids) := by
      exact (single_le_sum (fun i _ => Nat.zero_le (visits (kids 0 i))) (mem_univ g)).trans
        (single_le_sum (fun t _ => Nat.zero_le (∑i,visits (kids t i))) (mem_univ 0))
    by_cases a : H<wires (L 0) g
    · obtain ⟨w,hw,hbig,hs,hcost⟩ := ih 0 g a
      exact ⟨w,⟨0,g,hw⟩,hbig,hs,hcost.trans inc⟩
    · obtain ⟨hw,hh⟩ := stopped (kids 0 g) (by omega)
      exact ⟨_,⟨0,g,hw⟩,lt_of_lt_of_le on hg,by omega,hh ▸ inc⟩

theorem exponent_bound {H M : ℕ} (u : Run H M) (active : H<M) : 2^H<(visits u)^32 := by
  obtain ⟨w,_,hs,_,hh⟩ := direct_leaf u active
  calc
    (2:ℕ)^H < 2^(w*32) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = (2^w)^32 := pow_mul _ _ _
    _ ≤ (visits u)^32 := Nat.pow_le_pow_left hh _

#print axioms main_ceiling
#print axioms exponent_bound
#print axioms main_lower
#print axioms total
#print axioms small
#print axioms large
#print axioms direct_leaf

end Paper7.NativeVisits
