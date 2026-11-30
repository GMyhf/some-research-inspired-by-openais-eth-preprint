import Paper7.GlobalParityScopedBlocks

/-! Joining the source clone to the measured file uses only indices
actually visited in the parent traversal. The original top environment
and the signed item are preserved through every nested counter. -/
namespace Paper7.GlobalParityVisitedSplice
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityScopedBlocks
variable {A B:ℕ→Type}
theorem checked (a:∀{d},A d→(Fin d→ℕ)→X) (b:∀{d},B d→(Fin d→ℕ)→Y)
    (f:∀{e},(Fin k→Fin e)→A e→Blocks B e) (g:X→List Y) (valid:X→Prop)
    (p:Blocks A e) (i:Fin k→Fin e) (v:Fin e→ℕ) (u:Fin k→ℕ) (env:v∘i=u)
    (ok:∀x∈p.denote a v,valid x)
    (leaf:∀{e} (i:Fin k→Fin e) (x:A e) (v:Fin e→ℕ),v∘i=u→valid (a x v)→(f i x).denote b v=g (a x v)):
    (splice f p i).denote b v=(p.denote a v).flatMap g:=by
  induction p with
  | empty=>rfl
  | one x=>rw [splice,Blocks.denote,List.flatMap_singleton];exact leaf i x v env (ok _ (List.mem_singleton_self _))
  | append l r hl hr=>
    rw [splice,Blocks.denote,Blocks.denote,List.flatMap_append,hl _ _ env (fun y hy=>ok y (List.mem_append_left _ hy)),hr _ _ env (fun y hy=>ok y (List.mem_append_right _ hy))]
  | test c d y n hy hn=>
    rw [splice,Blocks.denote,Blocks.denote];simp only [Blocks.denote] at ok
    split <;>rename_i z
    · rw [if_pos z] at ok;exact hy _ _ env ok
    · rw [if_neg z] at ok;exact hn _ _ env ok
  | each n s h=>
    rw [splice,Blocks.denote,Blocks.denote,List.flatMap_assoc];apply List.flatMap_congr;intro j hj
    exact h _ _ ((GlobalParityLocatedBlocks.drop_ i v j).trans env) (fun y hy=>ok y (List.mem_flatMap.mpr ⟨j,hj,hy⟩))
  | measured c s h=>exact h _ _ ((GlobalParityLocatedBlocks.drop_ i v _).trans env) ok
#print axioms checked
end Paper7.GlobalParityVisitedSplice

