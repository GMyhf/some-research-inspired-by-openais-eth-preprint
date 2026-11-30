import Paper7.GlobalParityScopedBlocks
import Paper7.DNNFExplicitPinnedVisits

/-! A closed clause template becomes a real source-memory read program.
The boundedness test for numbered fields is required only of records
actually visited by this concrete file. -/
namespace Paper7.GlobalParityReadBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open DNNF.Explicit.PinnedFile
variable {A:ℕ→Type}
def draw (f:∀{e},(Fin k→Fin e)→A e→ReadPlan e):{e:ℕ}→Blocks A e→(Fin k→Fin e)→ReadPlan e
  | _,.empty,_=>.none_
  | _,.one a,i=>f i a
  | _,.append l r,i=>.append_ (draw f l i) (draw f r i)
  | _,.test a b y n,i=>.atLE a b (draw f y i) (draw f n i)
  | _,.each n s,i=>.each_ n (draw f s (Fin.castSucc∘i))
  | _,.measured c s,i=>.measured c (draw f s (Fin.castSucc∘i))
variable (a:∀{d},A d→(Fin d→ℕ)→X) (m:ℤ→Bool)
variable (f:∀{e},(Fin k→Fin e)→A e→ReadPlan e) (g:X→List Bool) (valid:X→Prop)
theorem correct (p:Blocks A e) (i:Fin k→Fin e) (v:Fin e→ℕ) (u:Fin k→ℕ)
    (env:v∘i=u) (ok:∀x∈p.denote a v,valid x)
    (leaf:∀{e} (i:Fin k→Fin e) (x:A e) (v:Fin e→ℕ),v∘i=u→valid (a x v)→(f i x).bits v m=g (a x v)):
    (draw f p i).bits v m=(p.denote a v).flatMap g:=by
  induction p with
  | empty=>rfl
  | one x=>rw [draw,Blocks.denote,List.flatMap_singleton];exact leaf i x v env (ok _ (List.mem_singleton_self _))
  | append l r hl hr=>
    rw [draw,append_bits,Blocks.denote,List.flatMap_append,hl _ _ env (fun y hy=>ok y (List.mem_append_left _ hy)),hr _ _ env (fun y hy=>ok y (List.mem_append_right _ hy))]
  | test b c y n hy hn=>
    rw [draw,at_le,Blocks.denote];simp only [Blocks.denote] at ok
    split <;>rename_i h
    · rw [if_pos h] at ok;exact hy _ _ env ok
    · rw [if_neg h] at ok;exact hn _ _ env ok
  | each n s h=>
    rw [draw,each_bits,Blocks.denote,List.flatMap_assoc];apply List.flatMap_congr;intro j hj
    exact h _ _ ((GlobalParityLocatedBlocks.drop_ i v j).trans env) (fun y hy=>ok y (List.mem_flatMap.mpr ⟨j,hj,hy⟩))
  | measured c s h=>exact h _ _ ((GlobalParityLocatedBlocks.drop_ i v _).trans env) ok
#print axioms correct
end Paper7.GlobalParityReadBlocks

