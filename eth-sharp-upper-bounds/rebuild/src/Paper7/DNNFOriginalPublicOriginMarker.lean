import Paper7.DNNFOriginalPublicOriginHandoff
import Paper7.WordMultiTapePreset

/-! The matrix origin supplied to the downstream adapter is written
by one genuine initial transition. The source and all other work cells
retain exactly their original contents. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
open OrdinarySource WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource Paper7.NativeArithmeticFile

def matrix (F : Family 3):=(recvT F).slot ((Handoff.adapterLayout F).slot 4)
def flag:=recvB.slot 8

def stamps (F : Family 3) (i : Fin (targetSize F+11)) : Option (Fin (9+8)→Bool):=
  if i=matrix F then some (fun j=>decide (j=flag)) else none

def bare (F : Family 3) (xs : List Raw.Input):=Sequential.transfer (fun _ : Fin 1=>false) (load F false (PrefixFile.originalInput xs))
def startControl (F : Family 3):=(Sequential.leftState (launch F) (load F true (PrefixFile.originalInput []))).register

theorem private_flag : sendB.lookup flag=none:=by
  change (Placement.Shared.sender oldTracks newTracks).lookup ((Placement.Shared.receiver 9 8).slot 8)=none
  rw [Placement.Shared.overlap];rfl

theorem sender_matrix (F : Family 3) : (sendT F).lookup (matrix F)=some (ports.slot 4):=by
  change (Placement.Shared.sender ports (Handoff.adapterLayout F)).lookup ((recvT F).slot ((Handoff.adapterLayout F).slot 4))=_
  exact (Placement.Shared.overlap ports (Handoff.adapterLayout F) ((Handoff.adapterLayout F).slot 4)).trans (by rw [(Handoff.adapterLayout F).lookup_slot];rfl)

theorem load_cell (F : Family 3) (m : Bool) (C : Config q 11 8) (i : Fin (targetSize F+11)) (z : ℤ) (j : Fin (9+8)) :
    (load F m C).tape i z j=(match (sendT F).lookup i,sendB.lookup j with
    | some t,some h=>C.tape t z h | _,_=>m && signal F i z j):=by
  cases h:(sendT F).lookup i <;> cases g:sendB.lookup j <;> simp [load, Placement.fill, ambient, h, g]

theorem blank_matrix (F : Family 3) (xs : List Raw.Input) (z : ℤ) (j : Fin (9+8)) :
    (bare F xs).tape (matrix F) z j=false:=by
  change (load F false (PrefixFile.originalInput xs)).tape (matrix F) z j=false
  rw [load_cell,sender_matrix];cases sendB.lookup j <;> rfl

theorem zero_heads (F : Family 3) (xs : List Raw.Input) (i : Fin (targetSize F+11)):
    (bare F xs).head i=0:=by
  change ((sendT F).lookup i).elim 0 (PrefixFile.originalInput xs).head=_
  cases (sendT F).lookup i with
  | none=>rfl
  | some j=>fin_cases j <;> rfl

theorem mark_difference (F : Family 3) (C : Config q 11 8) (i : Fin (targetSize F+11)) (z : ℤ) (j : Fin (9+8)) :
    (load F true C).tape i z j=(if i=matrix F ∧ z=0 ∧ j=flag then true else (load F false C).tape i z j):=by
  by_cases hit : i=matrix F ∧ z=0 ∧ j=flag
  · rw [if_pos hit]
    obtain ⟨rfl,rfl,rfl⟩:=hit
    rw [load_cell,private_flag]
    cases (sendT F).lookup (matrix F) <;> simp [signal,matrix,flag]
  · have neg : signal F i z j=false:=decide_eq_false hit
    rw [if_neg hit]
    unfold load Placement.fill
    cases (sendT F).lookup i <;> cases sendB.lookup j <;> simp [ambient,neg]

theorem marked (F : Family 3) (xs : List Raw.Input) :
    Sequential.transfer (startControl F) (Preset.paint (stamps F) (bare F xs))=
      Sequential.leftState (launch F) (load F true (PrefixFile.originalInput xs)):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨?_,?_,?_⟩
  · have const_ : (PrefixFile.originalInput []).register=(PrefixFile.originalInput xs).register:=rfl
    exact congrArg (fun reg=>Sequential.registers false reg (launch F)) const_
  · funext i;change ((sendT F).lookup i).elim 0 _=((sendT F).lookup i).elim 0 _;rfl
  funext i z j
  change (if z=(bare F xs).head i then (stamps F i).getD ((bare F xs).tape i z) j else (bare F xs).tape i z j)=
    (load F true (PrefixFile.originalInput xs)).tape i z j
  rw [zero_heads,mark_difference]
  change _=if i=matrix F ∧ z=0 ∧ j=flag then true else (bare F xs).tape i z j
  by_cases loc : i=matrix F
  · subst i;by_cases pos : z=0 <;> by_cases t : j=flag <;> simp [stamps,pos,t,blank_matrix]
  · simp [stamps,loc]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution.marked
