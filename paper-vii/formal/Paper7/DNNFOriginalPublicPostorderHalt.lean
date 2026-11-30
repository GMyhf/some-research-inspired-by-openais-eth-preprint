import Paper7.DNNFOriginalPublicTraversal

/-! The tree parser genuinely halts at its stop label. All previous
moves and every bit of its final postorder tape are unchanged. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Halting
open OrdinarySource WordSimulation.MultiTape

def terminal (q : Query 2 3 2→Bool):=decide (modeOf (q (.inl 0)) (q (.inl 1))=.stop)
def parser : Machine 2 3 2:=⟨Vector.ofFn (fun i=>if terminal (decodeKey i) then none else some (command (decodeKey i)))⟩
theorem choice (C : Config 2 3 2) :
    parser.table[code (read C)]=(if terminal (read C) then none else some (command (read C))):=by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem test (f : ℤ→Bool) (s : State) : terminal (read (logical f s))=decide (s.mode=.stop):=by
  change decide (modeOf (marks s.mode 0) (marks s.mode 1)=.stop)=_
  rw [mode_marks]

theorem step_state (f : ℤ→Bool) (s : State) : step parser (logical f s)=logical f (next s (f s.pc)):=by
  by_cases e : s.mode=.stop
  · have hit : parser.table[code (read (logical f s))]=none:=by rw [choice,test,if_pos (by simp [e])]
    rw [halted _ _ hit]
    obtain ⟨m,p,k,o⟩:=s;change m=.stop at e;subst m;rfl
  · apply Eq.trans _ (one f s)
    unfold step result
    rw [choice,test,if_neg (by simpa using e)]
    have table : machine.table[code (read (logical f s))]=some (command (read (logical f s))):=by
      change (Vector.ofFn _)[(code (read _)).val]=_
      rw [Vector.getElem_ofFn,decode_code]
    rw [table]

def evolve (f : ℤ→Bool) (s : State) : ℕ→State
  | 0=>s | t+1=>let p:=evolve f s t;next p (f p.pc)

theorem follows (f : ℤ→Bool) (s : State) (t : ℕ) :
    run parser (logical f s) t=logical f (evolve f s t) ∧ run machine (logical f s) t=logical f (evolve f s t):=by
  induction t with
  | zero=>exact ⟨rfl,rfl⟩
  | succ t ih=>exact ⟨(congrArg (step parser) ih.1).trans (step_state ..),(congrArg (step machine) ih.2).trans (one ..)⟩

def endState (s : Shape V) : State:=⟨.stop,(preorder s).length,[],postorder s⟩

theorem exact_run (s : Shape V) :
    let f:=bitsAt (preorder s)
    let src:=logical f ⟨.scan,0,[],[]⟩
    let R:=run parser src (phaseCost s+1)
    R=logical f (endState s) ∧ parser.table[code (read R)]=none:=by
  let f:=bitsAt (preorder s)
  let src:State:=⟨.scan,0,[],[]⟩
  let last_:State:=⟨.close,(preorder s).length,[],postorder s⟩
  have input : Reads f 0 (preorder s):=by intro j;simp [f,bitsAt]
  have ran : run machine (logical f src) (phaseCost s)=logical f last_:=by
    simpa only [Runs,Int.zero_add,List.nil_append,src,last_] using traversal s f 0 [] [] input
  have states:=follows f src (phaseCost s)
  have prior:=states.1.trans (states.2.symm.trans ran)
  have done_ : run parser (logical f src) (phaseCost s+1)=logical f (endState s):=by
    change step parser (run parser (logical f src) (phaseCost s))=_
    rw [prior,step_state];rfl
  refine ⟨done_,?_⟩
  change parser.table[code (read (run parser (logical f src) (phaseCost s+1)))]=none
  rw [done_,choice,test];rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Halting
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Halting.exact_run
