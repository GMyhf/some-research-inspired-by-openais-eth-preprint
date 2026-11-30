import Paper7.DNNFOriginalPublicOriginHandoff

/-! An arbitrary fixed row family can follow the ordinary source-tree
parser. Its three numerical parameters are zero, the physically counted
event number and the measured bag bound. Its Boolean data is exactly the
postorder word on the previously written tape. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource Paper7.NativeArithmeticFile

def collect (F : Family 3):=Placement.machine (sendT F) sendB PrefixFile.combined
def consume (F : Family 3):=Placement.machine (recvT F) recvB (Handoff.Measured.machine F)
def paired (F : Family 3):=Sequential.machine (collect F) (consume F) (launch F)
def markedInput (F : Family 3) (raw : List Raw.Input):=Sequential.leftState (launch F) (load F true (PrefixFile.originalInput raw))
def memoryLane (F : Family 3):=(recvT F).slot (Handoff.dataLane F)
def setupCost (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=PrefixFile.allowance (PrefixFile.payload s F).length (addressWidth m) w+4*(preorder s).length+5
def roof (s : Shape V) (w : ℕ):=max (postorder s).length w

theorem carry (F : Family 3) : ∃B d : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ),
    let xs:=postorder s
    let v:=dims xs.length w
    let raw:=PrefixFile.envelope s cnf w
    ∃t,t≤setupCost s cnf w+B*(roof s w+1)^d+1 ∧ let R:=run (paired F) (markedInput F raw) t
      (∀z,R.tape (memoryLane F) z (recvB.slot 0)=Interpreter.rows 0 (Streaming.sym false xs) (F.rows v) z) ∧
      (paired F).table.get (code (read R))=none:=by
  obtain ⟨B,d,physical⟩:=Handoff.Measured.physical F
  refine ⟨B,d,?_⟩;intro m s cnf w
  let ys:=postorder s
  let v:=dims ys.length w
  let xs:=PrefixFile.envelope s cnf w
  let src:=PrefixFile.originalInput xs
  let dst:=PrefixFile.phaseOutput xs (addressWidth m) w s
  obtain ⟨u,hu,heads,tapes_,stop⟩:=PrefixFile.source_run s cnf w
  let small:=run PrefixFile.combined src u
  let placed:=load F true small
  let mid:=Sequential.transfer (launch F) placed
  let ent:=Handoff.Measured.boot F v ys []
  have prior:=Placement.run_fill (sendT F) sendB PrefixFile.combined (ambient F _ true) src u
  have first_ : run (collect F) (load F true src) u=placed:=prior
  have done_ : (collect F).table.get (code (read (run (collect F) (load F true src) u)))=none:=by
    rw [first_];exact PrefixFile.placed_stop _ _ _ _ _ stop
  have input_ : Placement.restrict (recvT F) recvB mid=ent:=by
    apply handed
    · intro k;exact (congrFun heads (ports.slot k)).trans (measured_head xs _ w s k)
    · intro k z j;exact (congrArg (fun g=>g (ports.slot k) z (oldTracks.slot j)) tapes_).trans (measured_low xs _ w s k z j)
  have bound (i : Fin 3) : v i≤roof s w:=by
    fin_cases i
    · exact Nat.zero_le _
    · exact Nat.le_max_left .. 
    · exact Nat.le_max_right .. 
  obtain ⟨g,hg,mem,halt⟩:=physical v ys [] (roof s w) rfl bound (Nat.le_max_left ..)
  let Z:=run (Handoff.Measured.machine F) ent g
  let U:=Placement.fill (recvT F) recvB mid Z
  have second_ : run (consume F) mid g=U:=Placement.resume _ _ _ mid input_ rfl
  have final_ : (consume F).table.get (code (read U))=none:=PrefixFile.placed_stop _ _ _ _ _ halt
  obtain ⟨t,ht,fini,last_⟩:=Sequential.joined (collect F) (consume F) (launch F) (launch F) (load F true src) u g mid U done_
    (congrArg (Sequential.transfer (launch F)) first_) second_ final_
  refine ⟨t,?_,?_,fini⟩
  · change u≤setupCost s cnf w at hu;omega
  · intro z
    have read_:=congrArg (fun R=>Config.tape R (memoryLane F) z (recvB.slot 0)) last_
    have actual : U.tape (memoryLane F) z (recvB.slot 0)=Z.tape (Handoff.dataLane F) z 0:=by
      simp only [U,memoryLane,Placement.fill,(recvT F).lookup_slot,recvB.lookup_slot]
    have result_:=mem z;rw [List.append_nil] at result_
    exact read_.trans (actual.trans result_)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution.carry
