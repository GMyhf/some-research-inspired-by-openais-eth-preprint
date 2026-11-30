import Paper7.GlobalParityPublicBlocks

/-! Chronological offsets for printed gates, clauses and literal positions.
The prefix within a loop is physically measured by executing precisely
the earlier iterations. All offsets include their actual record widths. -/
namespace Paper7.GlobalParityWeightedPositions
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks
def charge (w:X→ℕ) (xs:List X):ℕ:=(xs.map w).sum
def tag (w:X→ℕ) (b:ℕ):List X→List (ℕ×X)
  | []=>[]
  | x::xs=>(b,x)::tag w (b+w x) xs
theorem plus_ (w:X→ℕ) (p q:List X):charge w (p++q)=charge w p+charge w q:=by simp [charge]
theorem joined (w:X→ℕ) (b:ℕ) (p q:List X):
    tag w b (p++q)=tag w b p++tag w (b+charge w p) q:=by
  induction p generalizing b with
  | nil=>simp [tag,charge]
  | cons x p ih=>simp only [List.cons_append,tag,ih,charge,List.map_cons,List.sum_cons,Nat.add_assoc]
def past (w:X→ℕ) (s:ℕ→List X) (n:ℕ):=charge w ((List.range n).flatMap s)
theorem range (w:X→ℕ) (s:ℕ→List X) (b n:ℕ):
    tag w b ((List.range n).flatMap s)=(List.range n).flatMap (fun i=>tag w (b+past w s i) (s i)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,joined,ih,List.flatMap_append,List.flatMap_singleton];rfl
def lift (f:Fin k→Fin m):Fin (k+1)→Fin (m+1):=Fin.lastCases (Fin.last m) (fun i=>(f i).castSucc)
theorem lifted (f:Fin k→Fin m) (v:Fin m→ℕ) (i:ℕ):extend v i∘lift f=extend (v∘f) i:=by
  funext j;refine Fin.lastCases ?_ (fun h=>?_) j <;> simp [Function.comp_def,lift,extend]
def idx (n:ℕ):Term (n+1):=.var (Fin.last n)
theorem idx_val (v:Fin n→ℕ) (i:ℕ):(idx n).eval (extend v i)=i:=by simp [idx,Term.eval,extend]
variable {A:ℕ→Type}
def locate (move:∀{k m},(Fin k→Fin m)→A k→A m) (cost:∀{k},A k→Printer Unit k):
    {k m:ℕ}→Blocks A k→(Fin k→Fin m)→Term m→Blocks (fun k=>Term k×A k) m
  | _,_,.empty,_,_=>.empty
  | _,_,.one a,f,b=>.one (b,move f a)
  | _,_,.append l r,f,b=>.append (locate move cost l f b)
    (.measured (pull f (l.emit cost)) (locate move cost r (Fin.castSucc∘f) (b.up.plus (idx _))))
  | _,_,.each n s,f,b=>.each (n.rename f)
    (.measured (forBound (idx _) (pull (lift (Fin.castSucc∘f)) (s.emit cost)))
      (locate move cost s (Fin.castSucc∘lift f) (b.up.up.plus (idx _))))
  | _,_,.test a b y n,f,i=>.test (a.rename f) (b.rename f) (locate move cost y f i) (locate move cost n f i)
  | _,_,.measured p s,f,b=>.measured (pull f p) (locate move cost s (lift f) b.up)
theorem mass (val:∀{k},A k→(Fin k→ℕ)→X) (cost:∀{k},A k→Printer Unit k) (w:X→ℕ)
    (ok:∀{k} (a:A k) v,(cost a).text v=List.replicate (w (val a v)) ()) (p:Blocks A d) (v:Fin d→ℕ):
    ((p.emit cost).text v).length=charge w (p.denote val v):=by
  rw [Blocks.emitted val cost (fun x=>List.replicate (w x) ()) ok]
  simp [charge,List.length_flatMap]
#print axioms range
#print axioms mass
end Paper7.GlobalParityWeightedPositions
