import Paper7.DNNFOriginalPublicHeaderReader
import Paper7.DNNFOriginalPublicProjectionFile
import Paper7.WordMultiTapeCounterSplit

/-! Lift an original grammar pass to the actual binary projection
header followed by its unchanged source. The additive cost counts
both width words, both high digits and the real per-symbol dispatch. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Fold
open BitStream SourceTape SourceTape.BagSource GateSource.Output OrdinaryFile.Writer

theorem digits_pass (f : Raw.Input→Stmt Z k) (a n : ℕ) (ran:Pass f s (List.replicate n .digit) h t):
    Pass (scan f) (st 0 0 0 a 0 0 s) (List.replicate n true) (h+2*n) (st 0 0 0 (a+n) 0 0 t):=by
  induction n generalizing s h a with
  | zero=>cases ran;simpa using Pass.nil (code:=scan f) (st 0 0 0 a 0 0 t)
  | succ n ih=>
    rw [List.replicate_succ] at ran ⊢
    cases ran with
    | @cons _ _ u q _ v _ step rest=>
      have both:=Pass.cons (original_a f a step) (ih (a+1) rest)
      rw [show u+1+v+2*(n+1)=(1+(1+u))+1+(v+2*n) by omega,show a+(n+1)=a+1+n by omega];exact both

theorem av_pass (f : Raw.Input→Stmt Z k) (a v n : ℕ) (s : Store Z k):
    Pass (scan f) (st 1 0 0 a v 0 s) (List.replicate n true) (4*n) (st 1 0 0 a (v+n) 0 s):=by
  induction n generalizing v with
  | zero=>simpa using Pass.nil (code:=scan f) (st 1 0 0 a v 0 s)
  | succ n ih=>
    rw [List.replicate_succ]
    have both:=Pass.cons (visible f a v s) (ih (v+1))
    rw [show 4*(n+1)=4+4*n by omega,show v+(n+1)=v+1+n by omega];exact both

theorem width_pass (f : Raw.Input→Stmt Z k) (a v n : ℕ) (ran:Pass f s (List.replicate n .slot) h t):
    Pass (scan f) (st 1 1 0 a v 0 s) (List.replicate n true) (h+3*n) (st 1 1 0 a v 0 t):=by
  induction n generalizing s h with
  | zero=>cases ran;simpa using Pass.nil (code:=scan f) (st 1 1 0 a v 0 t)
  | succ n ih=>
    rw [List.replicate_succ] at ran ⊢
    cases ran with
    | @cons _ _ u q _ v' _ step rest=>
      have both:=Pass.cons (original_w f a v step) (ih rest)
      convert both using 1;omega

theorem skip_pass (f : Raw.Input→Stmt Z k) (a v : ℕ) (xs : List Bool) (s : Store Z k):
    Pass (scan f) (st 1 1 1 a v xs.length s) xs (6*xs.length) (st 1 1 1 a v 0 s):=by
  induction xs with
  | nil=>exact .nil _
  | cons x xs ih=>
    have both:=Pass.cons (ignored f a v xs.length x s) ih
    convert both using 1;simp [Nat.mul_add,Nat.add_comm]

theorem body_pass (f : Raw.Input→Stmt Z k) (a v : ℕ) (xs : List Bool) (ran:Pass f s (xs.map .bit) h t):
    Pass (scan f) (st 1 1 1 a v 0 s) xs (h+4*xs.length) (st 1 1 1 a v 0 t):=by
  induction xs generalizing s h with
  | nil=>cases ran;simpa using Pass.nil (code:=scan f) (st 1 1 1 a v 0 t)
  | cons b xs ih=>
    cases ran with
    | @cons _ _ u q _ v' _ step rest=>
      have both:=Pass.cons (original_bit f a v b step) (ih rest)
      convert both using 1;simp only [List.length_cons];omega

theorem word_pass (f : Raw.Input→Stmt Z k) (a av w : ℕ) (xs metadata : List Bool) (len:metadata.length=2*a+3)
    (ran:Pass f s (Raw.file a w xs) h t):
    let bs:=List.replicate a true++false::(List.replicate av true++false::(List.replicate w true++false::(metadata++xs)))
    ∃u,u≤h+30*a+4*av+3*w+4*xs.length+40 ∧ Pass (scan f) (st 0 0 0 0 0 0 s) bs u (st 1 1 1 a av 0 t):=by
  rw [Raw.file,List.append_assoc] at ran
  obtain ⟨s1,h1,h23,sp1,r1,r23⟩:=Pass.cut f _ _ ran
  obtain ⟨s2,h2,h3,sp2,r2,r3⟩:=Pass.cut f _ _ r23
  have first_:=digits_pass f 0 a r1
  have second_:=av_pass f a 0 av s1
  simp only [Nat.zero_add] at first_ second_
  have third_:=width_pass f a av w r2
  have skips:=skip_pass f a av metadata s2
  rw [len] at skips
  have fourth_:=body_pass f a av xs r3
  have run_:=first_.join (Pass.cons (end_a f a s1) (second_.join (Pass.cons (end_visible f a av s1)
    (third_.join (Pass.cons (end_w f a av s2) (skips.join fourth_))))))
  exact ⟨_,by omega,run_⟩

theorem canonical (f : Raw.Input→Stmt Z k) (m n w : ℕ) (prune : Bool) (xs : List Bool)
    (ran:Pass f s (Raw.file (addressWidth (m+n)) w xs) h t):
    let a:=addressWidth (m+n);let av:=addressWidth m
    ∃u,u≤h+30*a+4*av+3*w+4*xs.length+40 ∧
      Pass (scan f) (st 0 0 0 0 0 0 s) (ProjectionHeader.put ⟨m,n,w,prune⟩ xs) u (st 1 1 1 a av 0 t):=by
  let a:=addressWidth (m+n)
  let headerBytes:=digits (a+1) (m+n)++digits (a+1) m++[prune]
  have len:headerBytes.length=2*a+3:=by simp [headerBytes,digits];omega
  have done_:=word_pass f a (addressWidth m) w xs headerBytes len ran
  simpa only [split_header,preCut,headerBytes,List.append_assoc,List.cons_append,List.nil_append] using done_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.canonical
