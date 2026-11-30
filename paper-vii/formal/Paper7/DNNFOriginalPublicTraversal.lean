import Paper7.DNNFOriginalPublicStack

/-! Exact traversal of an arbitrary valid public prefix grammar. The stack
is restored after the subtree, and the emitted postorder is independent
of all bag labels and clauses. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
open OrdinarySource WordSimulation.MultiTape

def Reads (f : ℤ→Bool) (p : ℤ) (xs : List Bool) := ∀j : Fin xs.length,f (p+j.val)=xs.get j

theorem pieces (f : ℤ→Bool) (p : ℤ) (xs ys : List Bool) (h : Reads f p (xs++ys)) :
    Reads f p xs ∧ Reads f (p+xs.length) ys := by
  constructor
  · intro i
    have hi : i.val<(xs++ys).length:=by simp;omega
    simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using h ⟨i.val,hi⟩
  · intro i
    have hi : xs.length+i.val<(xs++ys).length:=by simp
    simpa [List.getElem_append_right,add_assoc] using h ⟨xs.length+i.val,hi⟩

def Runs (f : ℤ→Bool) (s : State) (n : ℕ) (t : State) := run machine (logical f s) n=logical f t

theorem Runs.chain (f : ℤ→Bool) {s t u : State} {n m : ℕ} (a : Runs f s n t) (b : Runs f t m u) :
    Runs f s (n+m) u := by unfold Runs at *;rw [RecordSource.Printer.run_add,a,b]

theorem single (f : ℤ→Bool) (s : State) : Runs f s 1 (next s (f s.pc)):=one f s

theorem traversal (x : Shape V) (f : ℤ→Bool) (p : ℤ) (stack ys : List Bool)
    (h : Reads f p (preorder x)) :
    Runs f ⟨.scan,p,stack,ys⟩ (phaseCost x) ⟨.close,p+(preorder x).length,stack,ys++postorder x⟩ := by
  induction x generalizing p stack ys with
  | bag b=>
    have bit : f p=false:=by simpa using h ⟨0,by simp [preorder]⟩
    simpa [preorder,postorder,phaseCost,next,bit] using single f ⟨.scan,p,stack,ys⟩
  | attach l r hl hr=>
    let pg:=p+1
    let pr:=pg+(preorder l).length
    let pe:=pr+(preorder r).length
    let yL:=ys++postorder l
    let yR:=yL++postorder r
    obtain ⟨first,rest⟩:=pieces f p [true] (preorder l++preorder r) h
    have branch : f p=true:=by simpa using first ⟨0,by simp⟩
    have rest_ : Reads f pg (preorder l++preorder r):=by simpa [pg] using rest
    obtain ⟨left,right⟩:=pieces f pg _ _ rest_
    have A : Runs f ⟨.scan,p,stack,ys⟩ 1 ⟨.push,pg,stack,ys⟩:=by simpa [next,branch,pg] using single f ⟨.scan,p,stack,ys⟩
    have B : Runs f ⟨.push,pg,stack,ys⟩ 1 ⟨.scan,pg,false::stack,ys⟩:=single f ⟨.push,pg,stack,ys⟩
    have C : Runs f ⟨.scan,pg,false::stack,ys⟩ (phaseCost l) ⟨.close,pr,false::stack,yL⟩:=hl pg _ _ left
    have D : Runs f ⟨.close,pr,false::stack,yL⟩ 1 ⟨.scan,pr,true::stack,yL⟩:=single f ⟨.close,pr,false::stack,yL⟩
    have E : Runs f ⟨.scan,pr,true::stack,yL⟩ (phaseCost r) ⟨.close,pe,true::stack,yR⟩:=hr pr _ _ right
    have F : Runs f ⟨.close,pe,true::stack,yR⟩ 1 ⟨.close,pe,stack,yR++[true]⟩:=single f ⟨.close,pe,true::stack,yR⟩
    have Z:=(((((A.chain f B).chain f C).chain f D).chain f E).chain f F)
    have time : 1+1+phaseCost l+1+phaseCost r+1=phaseCost (.attach l r):=by simp [phaseCost];omega
    have pos : pe=p+(preorder (.attach l r)).length:=by simp [pe,pr,pg,preorder];omega
    simpa only [time,pos,yR,yL,postorder,List.append_assoc] using Z

theorem bounded (x : Shape V) : phaseCost x≤3*(preorder x).length := by
  have stronger (s : Shape V) : phaseCost s+1≤3*(preorder s).length := by
    induction s with
    | bag b=>change 1+1≤3*1;decide
    | attach a b ha hb=>simp only [phaseCost,preorder,List.length_cons,List.length_append];omega
  have h:=stronger x
  omega

theorem public_pass (s : Shape V) :
    let src:=bitsAt (preorder s)
    let C:=run machine (logical src ⟨.scan,0,[],[]⟩) (phaseCost s)
    C.head 0=(preorder s).length ∧ C.head 1=0 ∧ C.head 2=(postorder s).length ∧
    (∀j : Fin (postorder s).length,C.tape 2 j.val 0=(postorder s).get j) ∧ phaseCost s≤3*(preorder s).length := by
  let src:=bitsAt (preorder s)
  have loaded : Reads src 0 (preorder s):=by intro i;simp [src,bitsAt]
  have result:=traversal s src 0 [] [] loaded
  change run machine _ _=_ at result
  dsimp only
  rw [result]
  simpa [logical,head,digit,bitsAt] using bounded s

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.public_pass
