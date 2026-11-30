import Paper7.DNNFExplicitPinnedBinary
import Paper7.GlobalParityPublicArcNames

/-! Public loops for the original finite gate and clause lists. A
measured parameter is obtained by running a fixed printer and counting
its emitted symbols on the work tape. Every finite nesting is a single
ordinary counter printer with a polynomial clock. -/
namespace Paper7.GlobalParityPublicBlocks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
inductive Blocks (A:ℕ→Type):ℕ→Type where
  | empty:Blocks A k
  | one (a:A k):Blocks A k
  | append (left right:Blocks A k):Blocks A k
  | each (bound:Term k) (body:Blocks A (k+1)):Blocks A k
  | test (a b:Term k) (yes no:Blocks A k):Blocks A k
  | measured (p:Printer Unit k) (body:Blocks A (k+1)):Blocks A k
namespace Blocks
variable {A B:ℕ→Type} {X Z:Type}
def denote (val:∀{k},A k→(Fin k→ℕ)→X):{k:ℕ}→Blocks A k→(Fin k→ℕ)→List X
  | _,.empty,_=>[]
  | _,.one a,v=>[val a v]
  | _,.append l r,v=>denote val l v++denote val r v
  | _,.each n s,v=>(List.range (n.eval v)).flatMap (fun j=>denote val s (extend v j))
  | _,.test a b y n,v=>if a.eval v≤b.eval v then denote val y v else denote val n v
  | _,.measured p s,v=>denote val s (extend v (p.text v).length)
def emit (render:∀{k},A k→Printer Z k):{k:ℕ}→Blocks A k→Printer Z k
  | _,.empty=>WordSimulation.MultiTape.CounterCode.Stmt.Emitter.empty
  | _,.one a=>render a
  | _,.append l r=>WordSimulation.MultiTape.CounterCode.Stmt.Emitter.append (emit render l) (emit render r)
  | _,.each n s=>forBound n (emit render s)
  | _,.test a b y n=>ifLE a b (emit render y) (emit render n)
  | _,.measured p s=>Counted.withLength p (emit render s)
theorem emitted (val:∀{k},A k→(Fin k→ℕ)→X) (render:∀{k},A k→Printer Z k) (spell:X→List Z)
    (correct:∀{k} (a:A k) v,(render a).text v=spell (val a v)) (t:Blocks A d) (v:Fin d→ℕ):
    (t.emit render).text v=(t.denote val v).flatMap spell:=by
  induction t with
  | empty=>rfl
  | one a=>simpa only [denote,List.flatMap_singleton] using correct a v
  | append a b ha hb=>change _++_=(denote _ a _++denote _ b _).flatMap _;rw [ha,hb,List.flatMap_append]
  | each n a h=>rw [emit,repeated,denote,List.flatMap_assoc];apply List.flatMap_congr;intro j _;exact h _
  | test a b y n hy hn=>rw [emit,le_test,denote];split <;>first | exact hy _ | exact hn _
  | measured p s h=>exact h _
def bind (f:∀{k},A k→Blocks B k):{k:ℕ}→Blocks A k→Blocks B k
  | _,.empty=>.empty
  | _,.one a=>f a
  | _,.append a b=>.append (bind f a) (bind f b)
  | _,.each n s=>.each n (bind f s)
  | _,.test a b y n=>.test a b (bind f y) (bind f n)
  | _,.measured p s=>.measured p (bind f s)
theorem bound (a:∀{k},A k→(Fin k→ℕ)→X) (b:∀{k},B k→(Fin k→ℕ)→Z)
    (f:∀{k},A k→Blocks B k) (g:X→List Z) (correct:∀{k} (x:A k) v,(f x).denote b v=g (a x v))
    (t:Blocks A d) (v:Fin d→ℕ):(t.bind f).denote b v=(t.denote a v).flatMap g:=by
  induction t with
  | empty=>rfl
  | one x=>simpa only [denote,List.flatMap_singleton] using correct x v
  | append x y hx hy=>change _++_=(denote _ x _++denote _ y _).flatMap _;rw [hx,hy,List.flatMap_append]
  | each n t ht=>change (List.range _).flatMap _=((List.range _).flatMap _).flatMap _;rw [List.flatMap_assoc];apply List.flatMap_congr;intro i _;exact ht _
  | test a' b' y n hy hn=>simp only [bind,denote];split <;>first | exact hy _ | exact hn _
  | measured p t h=>exact h _
end Blocks
end Paper7.GlobalParityPublicBlocks
