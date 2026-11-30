import Paper7.DNNFOriginalPublicPrefixLayout

/-! From the original file one ordinary machine produces the postorder,
retaining both measured widths and the actual count of tree events.
The source scanner, its physical rewind and the tree traversal share
one tape and all stages halt in the same observed execution. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape
open SourceTape SourceTape.BagSource

def firstPhase:=Placement.machine front whole rewinder
def secondPhase:=Placement.machine rear low Halting.parser
def combined:=Sequential.machine firstPhase secondPhase (marks .scan)
def originalInput (xs : List Raw.Input):=Sequential.leftState (marks .scan) (wide (fromFile xs))
def phaseInput (xs : List Raw.Input) (a w : ℕ) (ys : List Bool):=Sequential.transfer (marks .scan) (wide (rewound xs a w ys))
def phaseOutput (xs : List Raw.Input) (a w : ℕ) (s : Shape V):=Placement.fill rear low (phaseInput xs a w (preorder s))
  (logical (bitsAt (preorder s)) (Halting.endState s))

theorem wide_transfer (C : Config q 9 8) (D : Config r 9 8) (b : Fin h→Bool) (heads : C.head=D.head) (tapes_ : C.tape=D.tape) :
    Sequential.transfer b (wide C)=Sequential.transfer b (wide D):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change (front.lookup i).elim 0 C.head=(front.lookup i).elim 0 D.head;rw [heads]
  · funext i z j
    unfold wide Placement.fill
    rw [tapes_];rfl

theorem source_run (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let xs:=envelope s F w
    let V:=phaseOutput xs (addressWidth m) w s
    ∃t,t≤allowance (payload s F).length (addressWidth m) w+4*(preorder s).length+5 ∧
      let R:=run combined (originalInput xs) t
      R.head=V.head ∧ R.tape=V.tape ∧ combined.table.get (code (read R))=none:=by
  let a:=addressWidth m
  let xs:=envelope s F w
  let ys:=preorder s
  let C:=fromFile xs
  let B:=rewound xs a w ys
  let V:=phaseInput xs a w ys
  let D:=phaseOutput xs a w s
  obtain ⟨u,hu,heads,tapes_,stop⟩:=ready s F w
  have embedded_:=Placement.run_fill front whole rewinder (background _) C u
  have first_ : firstPhase.table.get (code (read (run firstPhase (wide C) u)))=none:=by
    rw [show run firstPhase (wide C) u=_ from embedded_];exact placed_stop _ _ _ _ _ stop
  have hand : Sequential.transfer (marks .scan) (run firstPhase (wide C) u)=V:=by
    rw [show run firstPhase (wide C) u=_ from embedded_];exact wide_transfer (run rewinder C u) B _ heads tapes_
  have ports:=ready_ports xs a w ys
  have enter_ : Placement.restrict rear low V=logical (bitsAt ys) ⟨.scan,0,[],[]⟩:=projected B ys ports.1 ports.2
  obtain ⟨last_,end_⟩:=Halting.exact_run s
  have invoke_ : run secondPhase V (phaseCost s+1)=D:=Placement.resume rear low Halting.parser V enter_ last_
  have halted_ : secondPhase.table.get (code (read D))=none:=by
    rw [last_] at end_
    exact placed_stop _ _ _ _ _ end_
  obtain ⟨t,ht,halt,actual⟩:=Sequential.joined firstPhase secondPhase (marks .scan) (marks .scan) (wide C) u
    (phaseCost s+1) V D first_ hand invoke_ halted_
  have time:=bounded s
  exact ⟨t,by omega,congrArg Config.head actual,congrArg Config.tape actual,halt⟩

theorem counts (s : Shape V): (postorder s).length=(preorder s).length:=by
  induction s with | bag=>rfl | attach l r hl hr=>simp [postorder,preorder,hl,hr,Nat.add_assoc]

theorem final_fields (xs : List Raw.Input) (a w : ℕ) (s : Shape V) :
    let D:=phaseOutput xs a w s
    D.head 2=a ∧ D.head 4=(postorder s).length ∧ D.head 5=w ∧ D.head 10=(postorder s).length ∧
      ∀z,D.tape 10 z 0=bitsAt (postorder s) z:=by
  dsimp only
  rw [counts]
  exact ⟨rfl,rfl,rfl,by change ((postorder s).length:ℤ)=(preorder s).length;rw [counts],fun _=>rfl⟩

theorem original_tree (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    ∃t,t≤allowance (payload s F).length a w+4*(preorder s).length+5 ∧
      let R:=run combined (originalInput (envelope s F w)) t
      R.head 2=a ∧ R.head 4=(postorder s).length ∧ R.head 5=w ∧ R.head 10=(postorder s).length ∧
      (∀z,R.tape 10 z 0=bitsAt (postorder s) z) ∧ combined.table.get (code (read R))=none:=by
  obtain ⟨t,ht,heads,tapes_,stop⟩:=source_run s F w
  have data:=final_fields (envelope s F w) (addressWidth m) w s
  refine ⟨t,ht,?_,?_,?_,?_,?_,stop⟩
  · exact (congrFun heads 2).trans data.1
  · exact (congrFun heads 4).trans data.2.1
  · exact (congrFun heads 5).trans data.2.2.1
  · exact (congrFun heads 10).trans data.2.2.2.1
  · intro z;exact (congrArg (fun f=>f 10 z (0:Fin 8)) tapes_).trans (data.2.2.2.2 z)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile.original_tree
