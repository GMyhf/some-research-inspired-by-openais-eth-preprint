import CPThinSchedule
import SharpSparseStack

namespace ETHSharpOuter.SparseDfs
open Paper7.MainSparse
variable {V : Type}

def pending (qs : List (Paper7.MainSparse.Tree V)) : ℕ := (qs.map Paper7.MainSparse.Tree.nodes).sum
def leafMoney (cost : Form V→ℕ) (qs : List (Paper7.MainSparse.Tree V)) : ℕ :=
  ((qs.flatMap Paper7.MainSparse.Tree.leaves).map cost).sum

inductive LogicalStep (cost : Form V→ℕ) : List (Paper7.MainSparse.Tree V)×ℕ → List (Paper7.MainSparse.Tree V)×ℕ → Prop
  | fork (l r : Paper7.MainSparse.Tree V) (tail : List (Paper7.MainSparse.Tree V)) (acc : ℕ) :
      LogicalStep cost (.branch l r::tail,acc) (l::r::tail,acc)
  | pop (f : Form V) (tail : List (Paper7.MainSparse.Tree V)) (acc : ℕ) :
      LogicalStep cost (.leaf f::tail,acc) (tail,acc+cost f)

theorem pending_exact {cost : Form V→ℕ} {x y} (h : LogicalStep cost x y) :
    pending x.1 = pending y.1 + 1 := by
  cases h <;> simp only [pending,List.map_cons,List.sum_cons,Paper7.MainSparse.Tree.nodes] <;> omega

theorem money_exact {cost : Form V→ℕ} {x y} (h : LogicalStep cost x y) :
    x.2+leafMoney cost x.1 = y.2+leafMoney cost y.1 := by
  cases h <;> simp [leafMoney,List.flatMap_cons,Paper7.MainSparse.Tree.leaves,List.map_append,List.sum_append,Nat.add_assoc]

theorem traversal_semantics (cost : Form V→ℕ) (state : ℕ→List (Paper7.MainSparse.Tree V)×ℕ) (n : ℕ)
    (call : ∀ j<n,LogicalStep cost (state j) (state (j+1))) :
    pending (state 0).1 = pending (state n).1+n ∧
      (state 0).2+leafMoney cost (state 0).1 = (state n).2+leafMoney cost (state n).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p,m⟩ := ih (fun j hj=>call j (by omega))
    have e := pending_exact (call n (by omega))
    have v := money_exact (call n (by omega))
    exact ⟨by omega,m.trans v⟩

/-- If the genuine depth-first trace exhausts its stack, its visit count
is the *actual* number of tree nodes, and its streamed sum is exact. -/
theorem finished_sharp {V : Type} [Fintype V] [DecidableEq V] (F : Form V) (k : ℕ)
    (hk : 2≤k) (width_ : widthAtMost F k) (weight_ : (V→Bool)→ℕ)
    (state : ℕ→List (Paper7.MainSparse.Tree V)×ℕ) (n : ℕ)
    (init : state 0=([sparsify F k (ETHSharpOuter.sourceParameter k (Fintype.card V))],0))
    (done_ : (state n).1=[])
    (call : ∀ j<n,LogicalStep (fun G=>weight G weight_) (state j) (state (j+1))) :
    n = (sparsify F k (ETHSharpOuter.sourceParameter k (Fintype.card V))).nodes ∧
      (state n).2=weight F weight_ ∧ let v := Fintype.card V; let M := ETHSharpOuter.sourceParameter k v;
      n≤4*(depthConstant k M*v+1)*2^(v / ETHSharpOuter.quota (ETHSharpOuter.sourceScale v)) := by
  obtain ⟨u,v⟩ := traversal_semantics (fun G=>weight G weight_) state n call
  simp only [init,done_,pending,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero] at u
  simp only [init,done_,leafMoney,List.flatMap_nil,List.flatMap_cons,List.append_nil,List.map_nil,
    List.sum_nil,Nat.zero_add,Nat.add_zero] at v
  rw [ETHSharpOuter.tree_preserves_count] at v
  refine ⟨u.symm,v.symm,?_⟩
  rw [←u]
  exact ETHSharpOuter.tree_sharp_count F k hk width_

#print axioms finished_sharp
end ETHSharpOuter.SparseDfs





