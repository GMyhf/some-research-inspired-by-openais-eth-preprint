import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets

/-! Clique placement for the primal graph of a constraint system. The
hypotheses state ancestor order, depth, and path-connectedness of the actual
bag occurrences. An anchor and the common bag are both derived. -/

namespace Paper7.DNNF

variable {I V : Type} [DecidableEq I] [DecidableEq V]

structure RootOrder (I : Type) where
  anc : I→I→Prop
  depth : I→ℕ
  refl : ∀ i, anc i i
  trans : ∀ {i j k}, anc i j → anc j k → anc i k
  strict : ∀ {i j}, anc i j → i≠j → depth i<depth j
  comparable : ∀ {i j k}, anc i k → anc j k → anc i j ∨ anc j i

def RootOrder.Connected (R : RootOrder I) (S : Finset I) : Prop :=
  (∀ a∈S, ∀ b∈S, ∃ c∈S, R.anc c a ∧ R.anc c b) ∧
  ∀ a∈S, ∀ b∈S, ∀ z, R.anc a z → R.anc z b → z∈S

omit [DecidableEq I] in
theorem RootOrder.anchor (R : RootOrder I) (S : Finset I) (hs : S.Nonempty) (hc : R.Connected S) :
    ∃ a∈S, ∀ z∈S, R.anc a z := by
  obtain ⟨a,ha,least⟩ := S.exists_min_image R.depth hs
  refine ⟨a,ha,?_⟩
  intro z hz
  obtain ⟨c,hc',ca,cz⟩ := hc.1 a ha z hz
  by_cases e : c=a
  · exact e ▸ cz
  · exact (not_lt_of_ge (least c hc') (R.strict ca e)).elim

omit [DecidableEq I] [DecidableEq V] in
theorem RootOrder.helly (R : RootOrder I) (F : Finset V) (ne : F.Nonempty) (bags : V→Finset I)
    (connected : ∀ v∈F, R.Connected (bags v))
    (meeting : ∀ u∈F, ∀ v∈F, ∃ i, i∈bags u ∧ i∈bags v) :
    ∃ i, ∀ v∈F, i∈bags v := by
  classical
  have ht (v : F) : (bags v.val).Nonempty := by
    obtain ⟨i,h,_⟩ := meeting v.val v.property v.val v.property
    exact ⟨i,h⟩
  let a (v : F) := (R.anchor _ (ht v) (connected v.val v.property)).choose
  have has (v : F) : a v∈bags v.val ∧ ∀ z∈bags v.val, R.anc (a v) z :=
    (R.anchor _ (ht v) (connected v.val v.property)).choose_spec
  obtain ⟨v,hv⟩ := ne
  obtain ⟨k,_,deep⟩ := (Finset.univ : Finset F).exists_max_image (fun v => R.depth (a v)) ⟨⟨v,hv⟩,Finset.mem_univ _⟩
  refine ⟨a k,?_⟩
  intro v hv
  let u : F := ⟨v,hv⟩
  obtain ⟨z,hu,hk⟩ := meeting u.val u.property k.val k.property
  have ku := (has k).2 z hk
  have uu := (has u).2 z hu
  have uk : R.anc (a u) (a k) := by
    rcases R.comparable uu ku with forward | backward
    · exact forward
    · by_cases h : a k=a u
      · rw [h]; exact R.refl _
      · exact (not_lt_of_ge (deep u (Finset.mem_univ _)) (R.strict backward h)).elim
  exact (connected u.val u.property).2 _ (has u).1 _ hu _ uk ku

omit [DecidableEq I] in
/-- If every two variables of a constraint occur together in at least one
bag and each variable's occurrences form a connected subtree, all its
variables occur in a common bag. Empty constraints may be placed at root. -/
theorem RootOrder.constraint_bag [Fintype I] (R : RootOrder I) (root : I) (F : Finset V)
    (bag : I→Finset V)
    (connected : ∀ v∈F, R.Connected (Finset.univ.filter fun i => v∈bag i))
    (meeting : ∀ u∈F, ∀ v∈F, ∃ i, u∈bag i ∧ v∈bag i) :
    ∃ i, F⊆bag i := by
  classical
  by_cases ne : F.Nonempty
  · obtain ⟨i,hi⟩ := R.helly F ne _ connected (fun u hu v hv => by
      obtain ⟨j,ju,jv⟩ := meeting u hu v hv
      exact ⟨j,by simpa using ju,by simpa using jv⟩)
    exact ⟨i,fun v hv => by simpa using hi v hv⟩
  · exact ⟨root,by simp [Finset.not_nonempty_iff_eq_empty.mp ne]⟩

end Paper7.DNNF

#print axioms Paper7.DNNF.RootOrder.anchor
#print axioms Paper7.DNNF.RootOrder.helly
#print axioms Paper7.DNNF.RootOrder.constraint_bag
