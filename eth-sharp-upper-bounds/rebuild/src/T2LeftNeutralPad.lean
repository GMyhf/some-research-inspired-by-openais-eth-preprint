import NativeModeFoundation
import NativeModePadPorts
import NativeModePadContraction
import NativeModeMaskSumAudit

/-! The finite, actual padded layout. Individual source drafts below
are replayed out of the original provenance tree. -/


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 PermissionCoordinateInput
open scoped BigOperators

theorem one_wire_width : Nat.clog 2 ((2:Nat).choose 1)=1 := by
  calc
    Nat.clog 2 ((2:Nat).choose 1) = Nat.clog 2 ((2:Nat)^1) :=
      congrArg (Nat.clog 2) (by decide)
    _ = 1 := Nat.clog_pow 2 1 (by decide)
def padDecode (b : Bool) : NativeBlockDecode.Job :=
  ⟨2,1,[b],by decide,one_wire_width.symm⟩

def padChoice (b : Bool) : ChoiceWord 2 1 :=
  if b then ChoiceWord.skip (ChoiceWord.take ChoiceWord.nil)
  else ChoiceWord.take (ChoiceWord.skip ChoiceWord.nil)

theorem pad_choice_wire (b : Bool) : (padChoice b).encodePorts=[b] := by
  unfold ChoiceWord.encodePorts
  rw [binomial_eq_choose,one_wire_width,ChoiceWord.rank_fast_same]
  cases b <;> rfl

theorem pad_decode_exact (b : Bool) :
    (padDecode b).answer = [true,!b,b] := by
  have H : ChoiceWord.decodePorts 2 1 [b] = some (padChoice b) :=
    (congrArg (ChoiceWord.decodePorts 2 1) (pad_choice_wire b).symm).trans
      (ChoiceWord.decode_ports_encode (padChoice b))
  dsimp only [NativeBlockDecode.Job.answer,padDecode]
  rw [H]
  cases b <;> rfl
def padMask (b : Bool) : Fin 2 → Bool := ![!b,b]

theorem pad_mask_literal (b : Bool) :
    (padDecode b).answer = true::List.ofFn (padMask b) := by
  rw [pad_decode_exact]
  cases b <;> decide

def padTest : NativeTestProjection.Item 2 :=
  ⟨fun i=>decide (i.val=1),[]⟩

theorem pad_slots : NativePhysicalSlots.slots padTest.flags = [1] := by decide

def padLeftRun (b : Bool) := NativeTestProjection.Query.mk 2 (padMask b) padTest

theorem pad_left_semantic (p d : Nat) (b : Bool) :
    let a := (padLeftRun b).job
    MainDifferences.diff a.selected
      (fun T=>trackJet p d (monomialCount a.terms T : Int)) = (gate b : Jet p (d+1)) := by
  dsimp only
  have f : ∀ T : Finset (Fin (NativePhysicalSlots.slots padTest.flags).length),
      trackJet p d (monomialCount (padLeftRun b).job.terms T : Int)=1 := by
    intro T
    change trackJet p d (monomialCount [] T : Int)=1
    simpa only [monomialCount,List.filter_nil,List.length_nil,Nat.cast_zero]
      using NativeEmptyGroup.jet_zero p d
  simp_rw [f]
  cases b with
  | false =>
    have x : (padLeftRun false).job.selected=∅ := by decide
    rw [x]
    simp [MainDifferences.diff,gate]
  | true =>
    have x : (padLeftRun true).job.selected={⟨0,by decide⟩} := by decide
    rw [x]
    unfold MainDifferences.diff
    rw [show ({⟨0,by decide⟩} : Finset (Fin (NativePhysicalSlots.slots padTest.flags).length)) = insert ⟨0,by decide⟩ ∅ by simp,Finset.powerset_insert]
    simp [gate]

def padRightSupport (b : Bool) : Finset (Fin 2) :=
  Finset.univ.filter (fun i=>padMask b i=true)

theorem pad_right_semantic (p ell : Nat) (b : Bool) :
    (2 : Jet p ell)^(1-((padRightSupport b).image (fun _ : Fin 2=>(0:Fin 1))).card)=1 := by
  have h : ((padRightSupport b).image (fun _ : Fin 2=>(0:Fin 1))).card=1 := by
    cases b <;> decide
  simp [h]

#print axioms pad_decode_exact
#print axioms pad_mask_literal
#print axioms pad_left_semantic
#print axioms pad_right_semantic
end SharpETH.Compact.NeutralPadding




set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files PermissionCoordinateInput
open NativeModeJetResponse (leftValue rightValue)
open NativePortFilter (LeftPair)

def padPort (b : Bool) : LeftPair := ⟨1,1,1,fun _=>0,fun _=>0,0,0,fun _=>b⟩

theorem pad_port_bits (b : Bool) : (padPort b).out=[b] := by cases b <;> decide

def padDecoder (b : Bool) : NativePackedPair.Job :=
  ⟨padPort b,2,1,by decide,by rw [pad_port_bits,one_wire_width];rfl⟩

def padGroup (side b : Bool) : NativeBlockGroup.Group side where
  countMore := 0
  raw := [b]
  block _ := padDecoder b
  width _ := 2
  fit _ := le_rfl
  same _ := by cases side <;> cases b <;> decide

theorem pad_total_width (side b : Bool) : (padGroup side b).totalWidth=2 := by
  rfl

theorem pad_group_result (side b : Bool) : (padGroup side b).result=[true,!b,b] := by
  have answer : (padDecoder b).block.answer=[true,!b,b] := by
    have same : (padDecoder b).block = padDecode b := by
      cases b <;> rfl
    rw [same,pad_decode_exact]
  unfold NativeBlockGroup.Group.result
  change (if false∈(NativeBlockGroup.contents (padGroup side b) 1).1
    then [false] else true::(NativeBlockGroup.contents (padGroup side b) 1).2) = _
  simp [NativeBlockGroup.contents,NativeBlockGroup.good,NativeBlockGroup.code,
    NativeBlockGroup.tail,padGroup,NativeBlockGroup.Group.n,answer]

def padLeftJob (p d : Nat) (b : Bool) : NativeGroupedTests.Job :=
  ⟨padGroup false b,0,p,d,0,
    fun _=> ⟨fun i=>decide (i.val=1),[]⟩,fun _=> Nat.zero_le _⟩

def padRightJob (p ell : Nat) (b : Bool) : NativeGroupedVariable.Job :=
  ⟨padGroup true b,1,fun _=>0,p,ell⟩

theorem pad_left_valid (p d : Nat) (b : Bool) : (padLeftJob p d b).valid=true := by
  change (padGroup false b).result.headD false=true
  rw [pad_group_result]
  rfl

theorem pad_right_valid (p ell : Nat) (b : Bool) : (padRightJob p ell b).valid=true := by
  change (padGroup true b).result.headD false=true
  rw [pad_group_result]
  rfl

theorem pad_left_local (p d : Nat) (b : Bool) :
    leftValue (padLeftJob p d b) = (gate b : Jet p (d+1)) := by
  rw [leftValue,if_pos (pad_left_valid p d b)]
  unfold IsolatedProduct.Job.value
  change (∏ j : Fin 1,(padLeftJob p d b).script.exactJob.valueAt j) = _
  rw [Fin.prod_univ_one]
  have w : (padLeftJob p d b).word=padMask b := by
    apply List.ofFn_injective
    rw [NativeGroupedTests.literal_mask,NativeGroupedTests.Job.mask,if_pos (pad_left_valid p d b)]
    change (padGroup false b).result.tail = _
    have mask : [!b,b] = List.ofFn (padMask b) := by cases b <;> decide
    rw [pad_group_result]
    exact mask
  have a : (padLeftJob p d b).script.query 0 = padLeftRun b := by
    change NativeTestProjection.Query.mk 2 (padLeftJob p d b).word padTest = _
    rw [w,padLeftRun]
  unfold IsolatedProduct.Job.valueAt
  change MainDifferences.diff (((padLeftJob p d b).script.query 0).job.selected)
      (fun T=>trackJet p d (monomialCount (((padLeftJob p d b).script.query 0).job.terms) T : Int)) = _
  rw [a]
  exact pad_left_semantic p d b

theorem pad_right_local (p ell : Nat) (b : Bool) : rightValue (padRightJob p ell b)=1 := by
  rw [rightValue,if_pos (pad_right_valid p ell b)]
  have xm : (padRightJob p ell b).mask=[!b,b] := by
    rw [NativeGroupedVariable.Job.mask,if_pos (pad_right_valid p ell b)]
    change (padGroup true b).result.tail=_
    simp only [pad_group_result,List.tail_cons]
  have choice : (padRightJob p ell b).chosen=padRightSupport b := by
    unfold NativeGroupedVariable.Job.chosen padRightSupport
    rw [xm]
    refine Finset.ext (fun i=>?_)
    change i ∈ Finset.univ.filter (fun j : Fin 2 => [!b,b][j.val]?.getD false) ↔ _
    have lookup (j : Fin 2) : [!b,b][j.val]?.getD false = padMask b j := by
      cases b <;> fin_cases j <;> rfl
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,lookup]
  have x : (((padRightJob p ell b).task.S.image (padRightJob p ell b).v).card)=1 := by
    change (((padRightJob p ell b).chosen).image (fun _ : Fin 2=>(0:Fin 1))).card=1
    rw [choice]
    cases b <;> decide
  rw [x]
  simp [padRightJob]

#print axioms pad_group_result
#print axioms pad_left_local
#print axioms pad_right_local
end SharpETH.Compact.NeutralPadding



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile
open NativeBucket.Width.NativeModeMetadata (Environment)
open NativeVertexIngress (Packet)

structure Padded where
  a : Environment
  padding : Nat

def Padded.oldBits (a : Padded) (w : Fin (a.a.graph.E+a.padding)→Bool) :
    Fin a.a.graph.E→Bool :=
  fun i=>w (Fin.castAdd a.padding i)

def Padded.freshBit (a : Padded) (w : Fin (a.a.graph.E+a.padding)→Bool)
    (i : Fin a.padding) : Bool :=
  w (Fin.natAdd a.a.graph.E i)

def Padded.shape (a : Padded) (desc : List Bool) : OriginalGraph :=
  ⟨a.a.graph.E+a.padding,a.a.graph.V+a.padding,a.a.graph.H+a.padding,
    appended a.a.graph.x a.padding,appended a.a.graph.y a.padding,
    fun _=>false,fun _=>false,a.a.s,a.a.delta,a.a.p,a.a.d+1,desc⟩

def Padded.leftPacket (a : Padded) (j : Fin (a.a.graph.V+a.padding)) : Packet :=
  Fin.addCases a.a.leftPacket
    (fun _=>
      let l := padLeftJob a.a.p a.a.d false
      ⟨false,l.g.n,l.g.bank,l.config⟩) j

def Padded.rightPacket (a : Padded) (j : Fin (a.a.graph.H+a.padding)) : Packet :=
  Fin.addCases a.a.rightPacket
    (fun _=>
      let r := padRightJob a.a.p (a.a.d+1) false
      ⟨true,r.g.n,r.g.bank,NativeBucket.Width.NativeModeMetadata.rightConfig r⟩) j

def Padded.table (a : Padded) (i : Fin ((a.shape []).V+(a.shape []).H)) : Packet :=
  Fin.addCases a.leftPacket a.rightPacket i

def Padded.descriptor (a : Padded) : List Bool :=
  NativeVertexIngress.book_for (a.shape []) a.table

def Padded.graph (a : Padded) : OriginalGraph := a.shape a.descriptor

theorem padded_sealed (a : Padded) :
    a.graph.descriptor=NativeVertexIngress.book_for a.graph a.table := rfl

def Padded.leftData (a : Padded) (w : Fin a.graph.E→Bool) (j : Fin a.graph.V) :
    NativeVertexCall.Data :=
  Fin.addCases (fun i=>.inl (a.a.leftJob i (a.oldBits w)))
    (fun k=>.inl (padLeftJob a.a.p a.a.d (a.freshBit w k))) j

def Padded.rightData (a : Padded) (w : Fin a.graph.E→Bool) (j : Fin a.graph.H) :
    NativeVertexCall.Data :=
  Fin.addCases (fun i=>.inr (a.a.rightJob i (a.oldBits w)))
    (fun k=>.inr (padRightJob a.a.p (a.a.d+1) (a.freshBit w k))) j

def Padded.data (a : Padded) (w : Fin a.graph.E→Bool) (i : Fin (a.graph.V+a.graph.H)) :
    NativeVertexCall.Data := Fin.addCases (a.leftData w) (a.rightData w) i

theorem actual_old_query_left (a : Padded) (w : Fin a.graph.E→Bool) (i : Fin a.a.graph.V) :
    NativeDfsNetwork.PortWords.word a.graph.x (Fin.castAdd a.padding i) w =
      NativeDfsNetwork.PortWords.word a.a.graph.x i (a.oldBits w) :=
  old_port_order a.a.graph.x i w

theorem actual_old_query_right (a : Padded) (w : Fin a.graph.E→Bool) (i : Fin a.a.graph.H) :
    NativeDfsNetwork.PortWords.word a.graph.y (Fin.castAdd a.padding i) w =
      NativeDfsNetwork.PortWords.word a.a.graph.y i (a.oldBits w) :=
  old_port_order a.a.graph.y i w

theorem actual_new_query_left (a : Padded) (w : Fin a.graph.E→Bool) (i : Fin a.padding) :
    NativeDfsNetwork.PortWords.word a.graph.x (Fin.natAdd a.a.graph.V i) w =
      [a.freshBit w i] :=
  fresh_port_order a.a.graph.x i w

theorem actual_new_query_right (a : Padded) (w : Fin a.graph.E→Bool) (i : Fin a.padding) :
    NativeDfsNetwork.PortWords.word a.graph.y (Fin.natAdd a.a.graph.H i) w =
      [a.freshBit w i] :=
  fresh_port_order a.a.graph.y i w

#print axioms padded_sealed
#print axioms actual_old_query_left
#print axioms actual_old_query_right
#print axioms actual_new_query_left
#print axioms actual_new_query_right
end SharpETH.Compact.NeutralPadding


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile PermissionCoordinateInput
open NativeBucket.Width.NativeModeMetadata (Environment actual_ports_left actual_ports_right)
open NativeDfsNetwork.PortWords (word)

def Padded.leftEval (a : Padded) (i : Fin a.graph.V) (raw : List Bool) :
    Jet a.graph.p a.graph.ell :=
  Fin.addCases (fun j=>a.a.localEval (Fin.castAdd a.a.graph.H j) raw)
    (fun _=>gate (raw.headD false)) i

def Padded.rightEval (a : Padded) (i : Fin a.graph.H) (raw : List Bool) :
    Jet a.graph.p a.graph.ell :=
  Fin.addCases (fun j=>a.a.localEval (Fin.natAdd a.a.graph.V j) raw)
    (fun _=>1) i

def Padded.eval (a : Padded) (i : Fin (a.graph.V+a.graph.H)) :
    List Bool→Jet a.graph.p a.graph.ell :=
  Fin.addCases a.leftEval a.rightEval i

theorem left_query (g : OriginalGraph) (w : Fin g.E→Bool)
    (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell) (i : Fin g.V) :
    NativeVertexCall.queryWord g f w (Fin.castAdd g.H i)=word g.x i w := by
  have h := combined_port (localJob g f).geom (fun _ bits=>bits) w (Fin.castAdd g.H i)
  change NativeDfsLeaf.rowEntry g.x g.y (fun _ bits=>bits) (fun _ bits=>bits) w
    (Fin.castAdd g.H i)=NativeVertexCall.queryWord g f w (Fin.castAdd g.H i) at h
  rw [←h,NativeDfsLeaf.rowEntry,Fin.addCases_left]
  exact NativeDfsLeaf.left_ports g.x g.y i w

theorem right_query (g : OriginalGraph) (w : Fin g.E→Bool)
    (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell) (i : Fin g.H) :
    NativeVertexCall.queryWord g f w (Fin.natAdd g.V i)=word g.y i w := by
  have h := combined_port (localJob g f).geom (fun _ bits=>bits) w (Fin.natAdd g.V i)
  change NativeDfsLeaf.rowEntry g.x g.y (fun _ bits=>bits) (fun _ bits=>bits) w
    (Fin.natAdd g.V i)=NativeVertexCall.queryWord g f w (Fin.natAdd g.V i) at h
  rw [←h,NativeDfsLeaf.rowEntry,Fin.addCases_right]
  exact NativeDfsLeaf.right_ports g.x g.y i w

/-- Added dummy vertices have actual static packets independent of the
queried bit, and their one raw port is the new physical wire. -/
theorem neutral_left_packet (p d : Nat) (b : Bool) :
    let l := padLeftJob p d false
    (NativeVertexIngress.Packet.mk false l.g.n l.g.bank l.config).request [b] =
      (padLeftJob p d b).source := by
  cases b <;> rfl

theorem neutral_right_packet (p ell : Nat) (b : Bool) :
    let r := padRightJob p ell false
    (NativeVertexIngress.Packet.mk true r.g.n r.g.bank
      (NativeBucket.Width.NativeModeMetadata.rightConfig r)).request [b] =
      (padRightJob p ell b).source := by
  cases b <;> rfl

theorem padded_entry_packet (a : Padded) (w : Fin a.graph.E→Bool)
    (i : Fin (a.graph.V+a.graph.H)) :
    (a.table i).side::(a.table i).request (NativeVertexCall.queryWord a.graph a.eval w i) =
      (a.data w i).side::(a.data w i).raw := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [left_query]
    unfold Padded.table
    have split : (Fin.addCases a.leftPacket a.rightPacket
      (Fin.castAdd ((a.shape []).H) j))=a.leftPacket j := Fin.addCases_left ..
    rw [show (Fin.addCases a.leftPacket a.rightPacket (Fin.castAdd a.graph.H j))=a.leftPacket j from split]
    refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp only [Padded.data,Padded.leftPacket,Padded.leftData,Fin.addCases_left]
      rw [actual_old_query_left]
      exact congrArg (List.cons false) (NativeBucket.Width.NativeModeMetadata.left_packet_literal
        a.a k (a.oldBits w))
    · simp only [Padded.data,Padded.leftPacket,Padded.leftData,
        Fin.addCases_left,Fin.addCases_right]
      rw [actual_new_query_left]
      exact congrArg (List.cons false) (neutral_left_packet a.a.p a.a.d (a.freshBit w k))
  · rw [right_query]
    unfold Padded.table
    have split : (Fin.addCases a.leftPacket a.rightPacket
      (Fin.natAdd ((a.shape []).V) j))=a.rightPacket j := Fin.addCases_right ..
    rw [show (Fin.addCases a.leftPacket a.rightPacket (Fin.natAdd a.graph.V j))=a.rightPacket j from split]
    refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp only [Padded.data,Padded.rightPacket,Padded.rightData,
        Fin.addCases_right,Fin.addCases_left]
      rw [actual_old_query_right]
      exact congrArg (List.cons true) (NativeBucket.Width.NativeModeMetadata.right_packet_literal
        a.a k (a.oldBits w))
    · simp only [Padded.data,Padded.rightPacket,Padded.rightData,Fin.addCases_right]
      rw [actual_new_query_right]
      exact congrArg (List.cons true) (neutral_right_packet a.a.p (a.a.d+1) (a.freshBit w k))

theorem padded_entry_semantic (a : Padded) (w : Fin a.graph.E→Bool)
    (i : Fin (a.graph.V+a.graph.H)) :
    (a.data w i).out = words a.graph.p a.graph.ell (finiteReads a.graph.p a.graph.ell
      (a.eval i (NativeVertexCall.queryWord a.graph a.eval w i))) := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [left_query]
    refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp only [Padded.data,Padded.eval,Padded.leftData,Padded.leftEval,Fin.addCases_left]
      rw [actual_old_query_left]
      have h := NativeBucket.Width.NativeModeMetadata.actual_local_semantic a.a (a.oldBits w)
        (Fin.castAdd a.a.graph.H k)
      rw [left_query] at h
      have cut :
          a.a.data (a.oldBits w) (Fin.castAdd a.a.graph.H k) =
            Sum.inl (a.a.leftJob k (a.oldBits w)) :=
        Fin.addCases_left (m:=a.a.m.a.J) (n:=a.a.m.a.J) ..
      rw [cut] at h
      exact h
    · simp only [Padded.data,Padded.eval,Padded.leftData,Padded.leftEval,
        Fin.addCases_left,Fin.addCases_right]
      rw [actual_new_query_left]
      change (padLeftJob a.a.p a.a.d (a.freshBit w k)).out =
        words a.a.p (a.a.d+1) (finiteReads a.a.p (a.a.d+1) (gate (a.freshBit w k)))
      rw [NativeModeJetResponse.left_response,pad_left_local]
      rfl
  · rw [right_query]
    refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp only [Padded.data,Padded.eval,Padded.rightData,Padded.rightEval,
        Fin.addCases_right,Fin.addCases_left]
      rw [actual_old_query_right]
      have h := NativeBucket.Width.NativeModeMetadata.actual_local_semantic a.a (a.oldBits w)
        (Fin.natAdd a.a.graph.V k)
      rw [right_query] at h
      have cut :
          a.a.data (a.oldBits w) (Fin.natAdd a.a.graph.V k) =
            Sum.inr (a.a.rightJob k (a.oldBits w)) :=
        Fin.addCases_right (m:=a.a.m.a.J) (n:=a.a.m.a.J) ..
      rw [cut] at h
      exact h
    · simp only [Padded.data,Padded.eval,Padded.rightData,Padded.rightEval,Fin.addCases_right]
      change (padRightJob a.a.p (a.a.d+1) (a.freshBit w k)).out =
        words a.a.p (a.a.d+1) (finiteReads a.a.p (a.a.d+1) 1)
      rw [NativeModeJetResponse.right_response,pad_right_local]
      rfl

/-- Exact registered layout, with no guessed packet: source-size cap
for the transferred native callback is kept as an explicit hypothesis. -/
def padded_layout (a : Padded) (q : Nat) (cap : ∀ x i,(a.data x i).n≤q) :
    NativeVertexCall.Layout a.graph a.eval q :=
  ⟨a.table,padded_sealed a,a.data,cap,padded_entry_packet a,padded_entry_semantic a⟩

#print axioms padded_entry_packet
#print axioms padded_entry_semantic
#print axioms padded_layout
end SharpETH.Compact.NeutralPadding

namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile PermissionCoordinateInput
open NativeDfsControl
open NativeBucket.Width.NativeModeMetadata (Environment)
open scoped BigOperators

private theorem graph_eval_sum (g : OriginalGraph)
    (eval : Fin (g.V+g.H) → List Bool → Jet g.p g.ell) :
    (localJob g eval).original =
      ∑ w : Fin g.E → Bool, ∏ i : Fin (g.V+g.H),
        eval i (NativeVertexCall.queryWord g eval w i) := by
  rw [localJob_mask_sum, ←physical_mask_sum g.E]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  exact combined_port (localJob g eval).geom eval _ i

theorem padded_point_product (a : Padded) (w : Fin a.graph.E → Bool) :
    (∏ i : Fin (a.graph.V+a.graph.H), a.eval i (NativeVertexCall.queryWord a.graph a.eval w i)) =
      (∏ i : Fin (a.a.graph.V+a.a.graph.H), a.a.localEval i
        (NativeVertexCall.queryWord a.a.graph a.a.localEval (a.oldBits w) i)) *
      (factor (a.freshBit w) : Jet a.a.p (a.a.d+1)) := by
  rw [Fin.prod_univ_add (f := fun i : Fin (a.graph.V+a.graph.H) =>
    a.eval i (NativeVertexCall.queryWord a.graph a.eval w i))]
  rw [Fin.prod_univ_add (f := fun i : Fin (a.a.graph.V+a.a.graph.H) =>
    a.a.localEval i (NativeVertexCall.queryWord a.a.graph a.a.localEval (a.oldBits w) i))]
  simp only [left_query,right_query,Padded.eval,Fin.addCases_left,Fin.addCases_right]
  change (∏ j : Fin (a.a.graph.V+a.padding), _ ) * (∏ j : Fin (a.a.graph.H+a.padding), _) = _
  rw [Fin.prod_univ_add (f := fun j : Fin (a.a.graph.V+a.padding) =>
    a.leftEval j (NativeDfsNetwork.PortWords.word a.graph.x j w))]
  rw [Fin.prod_univ_add (f := fun j : Fin (a.a.graph.H+a.padding) =>
    a.rightEval j (NativeDfsNetwork.PortWords.word a.graph.y j w))]
  simp only [Padded.leftEval,Padded.rightEval,Fin.addCases_left,Fin.addCases_right,
    actual_old_query_left,actual_old_query_right,actual_new_query_left,
    List.headD_cons, Finset.prod_const_one, mul_one, factor]
  ac_rfl

/-- The original full Jet value is exactly preserved, not merely its
reconstructed scalar. This includes the physical zero-edge graph. -/
theorem padded_jet_exact (a : Padded) :
    (localJob a.graph a.eval).original =
      (localJob a.a.graph a.a.localEval).original := by
  rw [graph_eval_sum, graph_eval_sum]
  simp only [padded_point_product]
  exact appended_physical_contraction (R := Jet a.a.p (a.a.d+1)) a.a.graph.E a.padding
    (fun w => ∏ i : Fin (a.a.graph.V+a.a.graph.H), a.a.localEval i
      (NativeVertexCall.queryWord a.a.graph a.a.localEval w i))

def retainedPad (a : Environment) : Padded :=
  ⟨a,a.m.a.q.n⟩

/-- The positive-width D1 guard is independent of the original
wire count; precision is still measured on the declared n. -/
theorem retained_guards (a : Environment) (hn : 0<a.m.a.q.n)
    (p : a.p=a.m.a.q.n+1) :
    0 < (retainedPad a).graph.E ∧
      (retainedPad a).graph.p ≤ 1*((retainedPad a).graph.E+1) := by
  change 0<a.graph.E+a.m.a.q.n ∧ a.p≤1*(a.graph.E+a.m.a.q.n+1)
  omega

theorem retained_zero_wire (a : Environment) (zero : a.graph.E=0) :
    (retainedPad a).graph.E=a.m.a.q.n ∧
      (localJob (retainedPad a).graph (retainedPad a).eval).original =
        (localJob a.graph a.localEval).original := by
  refine ⟨?_,padded_jet_exact _⟩
  change a.graph.E+a.m.a.q.n=a.m.a.q.n
  omega

#print axioms graph_eval_sum
#print axioms padded_point_product
#print axioms padded_jet_exact
#print axioms retained_guards
#print axioms retained_zero_wire
end SharpETH.Compact.NeutralPadding