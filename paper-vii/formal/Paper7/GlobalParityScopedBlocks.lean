import Paper7.GlobalParityLocatedBlocks

/-! Nested scans for a live gate or occurrence must retain all public
parameters of its enclosing file. These traversals explicitly move the
old parameter coordinates through every new loop or measured register. -/
namespace Paper7.GlobalParityScopedBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
variable {A B:ℕ→Type}
def splice (f:∀{e},(Fin k→Fin e)→A e→Blocks B e):{e:ℕ}→Blocks A e→(Fin k→Fin e)→Blocks B e
  | _,.empty,_=>.empty
  | _,.one a,i=>f i a
  | _,.append l r,i=>.append (splice f l i) (splice f r i)
  | _,.test a b y n,i=>.test a b (splice f y i) (splice f n i)
  | _,.each n s,i=>.each n (splice f s (Fin.castSucc∘i))
  | _,.measured p s,i=>.measured p (splice f s (Fin.castSucc∘i))
variable (a:∀{d},A d→(Fin d→ℕ)→X) (b:∀{d},B d→(Fin d→ℕ)→Y)
variable (f:∀{e},(Fin k→Fin e)→A e→Blocks B e) (g:(Fin k→ℕ)→X→List Y)
variable (leaf:∀{e} (i:Fin k→Fin e) (x:A e) (v:Fin e→ℕ),(f i x).denote b v=g (v∘i) (a x v))
include leaf in
theorem exact_ (p:Blocks A e) (i:Fin k→Fin e) (v:Fin e→ℕ):
    (splice f p i).denote b v=(p.denote a v).flatMap (g (v∘i)):=by
  induction p with
  | empty=>rfl
  | one x=>simpa only [Blocks.denote,List.flatMap_singleton] using leaf i x v
  | append l r hl hr=>rw [splice,Blocks.denote,Blocks.denote,List.flatMap_append,hl,hr]
  | test c d y n hy hn=>simp only [splice,Blocks.denote];split <;>first | exact hy _ _ | exact hn _ _
  | each u s h=>
    rw [splice,Blocks.denote,Blocks.denote,List.flatMap_assoc];apply List.flatMap_congr;intro j _
    rw [h,GlobalParityLocatedBlocks.drop_]
  | measured q s h=>rw [splice,Blocks.denote,Blocks.denote,h,GlobalParityLocatedBlocks.drop_]
def forward (mv:∀{k m},(Fin k→Fin m)→A k→A m):{d e:ℕ}→Blocks A d→(Fin d→Fin e)→Blocks A e
  | _,_,.empty,_=>.empty
  | _,_,.one x,f=>.one (mv f x)
  | _,_,.append l r,f=>.append (forward mv l f) (forward mv r f)
  | _,_,.test a b y n,f=>.test (a.rename f) (b.rename f) (forward mv y f) (forward mv n f)
  | _,_,.measured p s,f=>.measured (pull f p) (forward mv s (lift f))
  | _,_,.each n s,f=>.each (n.rename f) (forward mv s (lift f))
theorem exactMove (mv:∀{k m},(Fin k→Fin m)→A k→A m)
    (rule:∀{k m} (r:Fin k→Fin m) (x:A k) (v:Fin m→ℕ),a (mv r x) v=a x (v∘r))
    (p:Blocks A d) (r:Fin d→Fin e) (v:Fin e→ℕ):(forward mv p r).denote a v=p.denote a (v∘r):=by
  induction p generalizing e with
  | empty=>rfl
  | one x=>change [a (mv r x) v]=[_];rw [rule]
  | append l s hl hs=>rw [forward,Blocks.denote,Blocks.denote,hl,hs]
  | test c d y n hy hn=>simp only [forward,Blocks.denote,Term.renamed];split <;>first | exact hy _ _ | exact hn _ _
  | measured p s h=>rw [forward,Blocks.denote,Blocks.denote,h,lifted];rfl
  | each n s h=>rw [forward,Blocks.denote,Blocks.denote,Term.renamed];apply List.flatMap_congr;intro j _;rw [h,lifted]
#print axioms exact_
#print axioms exactMove
end Paper7.GlobalParityScopedBlocks

