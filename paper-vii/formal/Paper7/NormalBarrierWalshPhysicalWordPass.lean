import Paper7.NormalBarrierWalshPhysicalInterleave

/-! A pair of monotone physical read heads prints the completed butterfly
words in their required order. Each nonempty coefficient contributes two
boundary transitions, independent of the position of its word on tape. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
structure Piece where
  head:Pair
  tail:List Pair
def Piece.content (x:Piece):List Pair:=x.head::x.tail
def both (x:Piece):List Digit:=stream false true x.content++stream true true x.content
def packed (xs:List Piece):List Port:=xs.flatMap (fun x=>block true x.content)
def result_ (xs:List Piece):List Digit:=xs.flatMap both
def Fits (f:ℤ→Port) (p:ℤ) (xs:List Port):Prop:=∀i:ℕ,f (p+i)=xs[i]?.getD none
theorem fit_front (h:Fits f p (a++b)) (i:Fin a.length):f (p+i.val)=a[i.val]:=by
  rw [h, List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
theorem fit_back (h:Fits f p (a++b)):Fits f (p+a.length) b:=by
  intro i
  have r:=h (a.length+i)
  simpa only [Nat.cast_add,add_assoc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using r
theorem boundary (xs:List Piece):mark ((packed xs)[0]?.getD none)=true:=by cases xs <;>rfl

theorem piece (x:Piece) (p q:ℤ) (old:List Digit) (f g:ℤ→Port)
    (L:∀i:Fin x.content.length,f (p+i.val)=(block true x.content)[i.val]'(by rw [block_length];exact i.isLt))
    (R:∀i:Fin x.content.length,g (q+i.val)=(block true x.content)[i.val]'(by rw [block_length];exact i.isLt))
    (l:mark (f (p+x.content.length))=true) (r:mark (g (q+x.content.length))=true):
    Runs trans f g (frame false true p q old) (2*x.content.length+2)
      (frame false true (p+x.content.length) (q+x.content.length) (old++both x)):=by
  let n:=x.content.length;let u:=stream false true x.content
  have a:=pass x.content false true p q old f g (by simp [Piece.content]) L
  have b:=turn_ false (p+n) q (old++u) f g l
  have c:=pass x.content true true q (p+n) (old++u) f g (by simp [Piece.content]) R
  have d:=turn_ true (q+n) (p+n) ((old++u)++stream true true x.content) f g r
  have seq:=((a.chain trans b).chain trans c).chain trans d
  change Runs trans f g _ (n+1+n+1) (frame false true _ _ _) at seq
  rw [show n+1+n+1=2*x.content.length+2 by dsimp only [n];omega] at seq
  simpa only [u,both,List.append_assoc] using seq

theorem all_pieces (xs:List Piece) (p q:ℤ) (old:List Digit) (f g:ℤ→Port)
    (L:Fits f p (packed xs)) (R:Fits g q (packed xs)):
    Runs trans f g (frame false true p q old) (2*(packed xs).length+2*xs.length)
      (frame false true (p+(packed xs).length) (q+(packed xs).length) (old++result_ xs)):=by
  induction xs generalizing p q old with
  | nil=>simp [Runs,run,packed,result_]
  | cons x xs ih=>
    let a:=block true x.content;let rest:=packed xs;let n:=x.content.length
    change Fits f p (a++rest) at L
    change Fits g q (a++rest) at R
    have size:a.length=n:=block_length .. 
    have L':Fits f (p+n) rest:=size ▸ fit_back L
    have R':Fits g (q+n) rest:=size ▸ fit_back R
    have bound {f':ℤ→Port} {p':ℤ} (h:Fits f' (p'+n) rest):mark (f' (p'+n))=true:=by
      have first:f' (p'+n)=rest[0]?.getD none:=by simpa using h 0
      rw [first];exact boundary xs
    have step_:=piece x p q old f g (fun i=>fit_front L ⟨i.val,size.symm ▸ i.isLt⟩)
      (fun i=>fit_front R ⟨i.val,size.symm ▸ i.isLt⟩) (bound L') (bound R')
    have tail_:=ih (p+n) (q+n) (old++both x) L' R'
    have total:=step_.chain trans tail_
    change Runs trans f g _ (2*n+2+(2*rest.length+2*xs.length))
      (frame false true (p+n+rest.length) (q+n+rest.length) ((old++both x)++result_ xs)) at total
    change Runs trans f g _ (2*(a++rest).length+2*(x::xs).length)
      (frame false true (p+(a++rest).length) (q+(a++rest).length) (old++(both x++result_ xs)))
    simpa only [List.length_append,List.length_cons,size,Nat.cast_add,add_assoc,List.append_assoc, Nat.mul_add,
      Nat.mul_one,show 2*n+(2*rest.length+(2*xs.length+2))=2*n+(2+(2*rest.length+2*xs.length)) by omega] using total

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.all_pieces

