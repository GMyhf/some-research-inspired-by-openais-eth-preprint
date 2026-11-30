import Paper7.GlobalParityLocatedBlocks

/-! The source builds matching and conjunction circuits recursively
from the final item. This counter program traverses that same order by
reversing the public loops and measuring each reverse index. -/
namespace Paper7.GlobalParityReverseBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
def copies (n:Term d):Printer Unit d:=forBound n (letter ())
theorem copied (n:Term d) (v:Fin d→ℕ):((copies n).text v).length=n.eval v:=by
  rw [copies,repeated];change ((List.range _).flatMap (fun _=>[()])).length=_
  rw [List.length_flatMap];simp
def index_ (n j:Term d):Term d:=(n.minus (.constant 1)).minus j
theorem index_val (n j:Term d) (v:Fin d→ℕ):(index_ n j).eval v=n.eval v-1-j.eval v:=rfl
variable {A:ℕ→Type} (mv:∀{k m},(Fin k→Fin m)→A k→A m)
def backward:{d e:ℕ}→Blocks A d→(Fin d→Fin e)→Blocks A e
  | _,_,.empty,_=>.empty
  | _,_,.one x,f=>.one (mv f x)
  | _,_,.append l r,f=>.append (backward r f) (backward l f)
  | _,_,.test a b y n,f=>.test (a.rename f) (b.rename f) (backward y f) (backward n f)
  | _,_,.measured p s,f=>.measured (pull f p) (backward s (lift f))
  | _,_,.each n s,f=>.each (n.rename f) (.measured (copies (index_ (n.rename f).up (idx _))) (backward s (lift (Fin.castSucc∘f))))
theorem down (n:ℕ):(List.range n).reverse=(List.range n).map (n-1-·):=by
  conv_lhs=>rw [List.range_eq_range',List.reverse_range']
  simp
variable (val_:∀{k},A k→(Fin k→ℕ)→X)
variable (moved:∀{k m} (e:Fin k→Fin m) (a:A k) (v:Fin m→ℕ),val_ (mv e a) v=val_ a (v∘e))
include moved in
theorem exact_ (p:Blocks A d) (f:Fin d→Fin e) (v:Fin e→ℕ):
    (backward mv p f).denote val_ v=(p.denote val_ (v∘f)).reverse:=by
  induction p generalizing e with
  | empty=>rfl
  | one a=>change [val_ (mv f a) v]=[val_ a (v∘f)];rw [moved]
  | append l r hl hr=>rw [backward,Blocks.denote,Blocks.denote,List.reverse_append,hr,hl]
  | test a b y n hy hn=>simp only [backward,Blocks.denote,Term.renamed];split <;>first | exact hy _ _ | exact hn _ _
  | measured c s h=>
    let z:=(c.text (v∘f)).length
    change (backward mv s (lift f)).denote val_ (extend v z)=_
    rw [h,lifted];rfl
  | each n s h=>
    rw [backward,Blocks.denote,Blocks.denote,Term.renamed,List.reverse_flatMap,down,List.flatMap_map]
    apply List.flatMap_congr;intro j _
    rw [Blocks.denote,copied,index_val,Term.lifted,Term.renamed,idx_val,h,lifted,GlobalParityLocatedBlocks.drop_];rfl
#print axioms exact_
end Paper7.GlobalParityReverseBlocks

