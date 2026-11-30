import Paper7.NormalBarrierPhysical

/-! Given bounded ownership, vertices can be grouped into a genuinely
balanced physical cut without changing the network or the ownership
of any original input. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
open DNNF
variable {E V I:Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def pre (o:I→V) (A:Finset V) := Finset.univ.filter (fun i => o i∈A)

theorem owner_balance (o:I→V) (small:∀v,3*(pre o {v}).card≤Fintype.card I) :
    ∃A:Finset V,Balanced (Fintype.card I) (pre o A) := by
  classical
  let w := Fintype.card I
  by_cases empty:w=0
  · refine ⟨∅,?_⟩
    simp [DNNF.Balanced,pre,show Fintype.card I=0 from empty]
  let legal := (Finset.univ:Finset (Finset V)).filter (fun A => 3*(pre o A).card<w)
  have init : ∅∈legal := by simp [legal,pre,Nat.pos_of_ne_zero empty]
  obtain ⟨A,hA,maximal⟩ := legal.exists_max_image Finset.card ⟨∅,init⟩
  have few := (Finset.mem_filter.mp hA).2
  have proper : A≠Finset.univ := by
    rintro rfl; have card : (pre o Finset.univ).card=w := by simp [pre,w]
    rw [card] at few; omega
  obtain ⟨v,hv⟩ : ∃v:V,v∉A := by
    by_contra! all; exact proper (Finset.eq_univ_of_forall all)
  have full : w≤3*(pre o (insert v A)).card := by
    by_contra! late
    have h := maximal (insert v A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,late⟩)
    rw [Finset.card_insert_of_notMem hv] at h; omega
  have incl : pre o (insert v A)⊆pre o A∪pre o {v} := by
    intro i hi; simp only [pre,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_univ,true_and] at hi ⊢
    exact hi.symm
  have bound := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have cap := small v
  exact ⟨insert v A,full,by change 3*(pre o (insert v A)).card≤2*w; omega⟩

theorem balanced_sites (G:Geometry E V I) (small:∀v,3*(pre G.owner {v}).card≤Fintype.card I) :
    ∃c:V→Bool,Balanced (Fintype.card I) (originals G c) := by
  obtain ⟨A,ok⟩ := owner_balance G.owner small
  refine ⟨fun v => decide (v∈A),?_⟩
  simpa only [originals,pre,decide_eq_true_eq] using ok

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.balanced_sites
