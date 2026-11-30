import Paper7.GlobalParityWeightedPositions

/-! Every computed offset of a source item is the sum of its predecessors'
weights. In particular the integer preceding a gate or a literal is
obtained from the same physical source traversal that emits that item. -/
namespace Paper7.GlobalParityLocatedBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
variable {A:ℕ→Type} {X:Type}
def valued (a:∀{d},A d→(Fin d→ℕ)→X) {k:ℕ} (x:Term k×A k) (v:Fin k→ℕ):ℕ×X:=(x.1.eval v,a x.2 v)
theorem drop_ (f:Fin k→Fin m) (v:Fin m→ℕ) (i:ℕ):extend v i∘(Fin.castSucc∘f)=v∘f:=by
  funext j;simp [Function.comp_def,extend]
variable (a:∀{k},A k→(Fin k→ℕ)→X) (mv:∀{k m},(Fin k→Fin m)→A k→A m) (cost:∀{k},A k→Printer Unit k) (w:X→ℕ)
variable (move_:∀{k m} (e:Fin k→Fin m) (x:A k) (v:Fin m→ℕ),a (mv e x) v=a x (v∘e))
variable (width_:∀{k} (x:A k) v,(cost x).text v=List.replicate (w (a x v)) ())
include width_ in
theorem earlier (s:Blocks A (k+1)) (f:Fin k→Fin m) (v:Fin m→ℕ) (j:ℕ):
    ((forBound (idx m) (pull (lift (Fin.castSucc∘f)) (s.emit cost))).text (extend v j)).length=
      past w (fun t=>s.denote a (extend (v∘f) t)) j:=by
  rw [repeated,idx_val]
  have ov (h:ℕ):
      (pull (lift (Fin.castSucc∘f)) (s.emit cost)).text (extend (extend v j) h)=
        (s.emit cost).text (extend (v∘f) h):=by
    change (s.emit cost).text (extend (extend v j) h∘lift (Fin.castSucc∘f))=_
    rw [lifted,drop_]
  let g:ℕ→List Unit:=fun h=>(s.emit cost).text (extend (v∘f) h)
  let r:ℕ→List X:=fun h=>s.denote a (extend (v∘f) h)
  have rep: ((List.range j).flatMap (fun h=>(pull (lift (Fin.castSucc∘f)) (s.emit cost)).text (extend (extend v j) h)))=
      (List.range j).flatMap g:=List.flatMap_congr (fun i _=>ov i)
  rw [rep]
  change ((List.range j).flatMap g).length=charge w ((List.range j).flatMap r)
  generalize List.range j=l
  induction l with
  | nil=>rfl
  | cons i l ih=>rw [List.flatMap_cons,List.flatMap_cons,List.length_append,plus_,ih];exact congrArg (·+_) (mass a cost w width_ s _)
include move_ width_ in
theorem correct (s:Blocks A k) (f:Fin k→Fin m) (b:Term m) (v:Fin m→ℕ):
    (locate mv cost s f b).denote (valued a) v=tag w (b.eval v) (s.denote a (v∘f)):=by
  induction s generalizing m with
  | empty=>rfl
  | one x=>change [(b.eval v,a (mv f x) v)]=[(b.eval v,a x (v∘f))];rw [move_]
  | append l r hl hr=>
    let n:=((l.emit cost).text (v∘f)).length
    change (locate mv cost l f b).denote _ v++(locate mv cost r (Fin.castSucc∘f) (b.up.plus (idx m))).denote _ (extend v n)=_
    rw [hl,hr,drop_];change _++tag w (b.up.eval (extend v n)+(idx m).eval (extend v n)) _=tag w _ (_++_)
    rw [joined,Term.lifted,idx_val,show n=charge w (l.denote a (v∘f)) from mass a cost w width_ l _]
  | each n s h=>
    simp only [locate,Blocks.denote,Term.renamed,range]
    apply List.flatMap_congr;intro j _
    let q:=((forBound (idx m) (pull (lift (Fin.castSucc∘f)) (s.emit cost))).text (extend v j)).length
    change (locate mv cost s (Fin.castSucc∘lift f) (b.up.up.plus (idx _))).denote _ (extend (extend v j) q)=_
    rw [h,drop_,lifted]
    change tag w (b.up.up.eval (extend (extend v j) q)+(idx _).eval (extend (extend v j) q)) _=_
    rw [Term.lifted,Term.lifted,idx_val,show q=_ from earlier a cost w width_ s f v j]
  | test c d y n hy hn=>simp only [locate,Blocks.denote,Term.renamed];split <;>first | exact hy _ _ _ | exact hn _ _ _
  | measured p s h=>
    let n:=(p.text (v∘f)).length
    change (locate mv cost s (lift f) b.up).denote _ (extend v n)=_
    rw [h,lifted,Term.lifted];rfl
#print axioms correct
end Paper7.GlobalParityLocatedBlocks
