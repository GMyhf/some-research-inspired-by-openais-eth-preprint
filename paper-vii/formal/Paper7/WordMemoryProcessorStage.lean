import Paper7.WordMemoryProcessor

/-! A processor step emits concrete raw memory pins, computes its next
register state, and enforces the unique zero reply on inactive or write slots. -/
namespace Paper7.WordSimulation.PackedLog
open Arithmetic

abbrev StepOut (s b B : ℕ) := Fin s ⊕ (SourcePin b B ⊕ Unit)

def issueReply {s b B : ℕ} := (Fin s ⊕ Fin B) ⊕ SourcePin b B

def emitPorts (s b B : ℕ) : Block (issueReply (s := s) (b := b) (B := B)) (SourcePin b B) :=
  let data := Block.muxVector (.inr .write) (fun j => .inr (.word j)) (fun j => .inl (.inr j))
  (Block.fork (.wire Sum.inr) data).project (fun z => match z with
    | .active => .inl .active | .write => .inl .write | .addr j => .inl (.addr j) | .word j => .inr j)

def cleanSlot (s b B : ℕ) : Block (issueReply (s := s) (b := b) (B := B)) Unit :=
  Block.combine (· || ·) (.binary (fun a w => a && !w) (.inr .active) (.inr .write))
    (zeroTest B (fun j => .inl (.inr j)))

def stage (c : Processor s b B) : Block (Fin s ⊕ Fin B) (StepOut s b B) :=
  (c.issue.reindex Sum.inl).thread
    (.fork (c.advance.reindex Sum.inl) (.fork (emitPorts s b B) (cleanSlot s b B)))

def stageInput (v : State s) (r : BitVec B) := Sum.elim v (bits r)

theorem issued {s b B : ℕ} (v : State s) (r : BitVec B) (p : SourcePin b B → Bool) :
    rawAction ((emitPorts s b B).run (Sum.elim (stageInput v r) p)) = posted (rawAction p) r := by
  have word (j : Fin B) : (emitPorts s b B).run (Sum.elim (stageInput v r) p) (.word j) =
      if p .write then p (.word j) else bits r j := by
    simp [emitPorts,Block.run,stageInput]
  have A : (emitPorts s b B).run (Sum.elim (stageInput v r) p) .active = p .active := rfl
  have W : (emitPorts s b B).run (Sum.elim (stageInput v r) p) .write = p .write := rfl
  have K (j : Fin b) : (emitPorts s b B).run (Sum.elim (stageInput v r) p) (.addr j) = p (.addr j) := rfl
  cases h : p .active <;> cases h' : p .write <;>
    simp [rawAction,A,W,K,word,h,h',posted,bitWord_bits]

theorem cleanSlot_run (v : State s) (r : BitVec B) (p : SourcePin b B → Bool) :
    (cleanSlot s b B).run (Sum.elim (stageInput v r) p) () = checked (rawAction p) r := by
  have z : (∀ i, bits r i = false) ↔ r=0 := by
    have ez (i : Fin B) : bits (0 : BitVec B) i = false := Nat.zero_testBit _
    simpa only [ez] using (bit_eq r 0)
  cases h : p .active <;> cases hw : p .write <;>
    simp [cleanSlot,Block.run,zeroTest_run,stageInput,checked,rawAction,isRead,h,hw,z]

theorem stage_spec (c : Processor s b B) (v : State s) (r : BitVec B) :
    let out := (stage c).run (stageInput v r)
    (fun i => out (.inl i)) = next c v r ∧
      rawAction (fun p => out (.inr (.inl p))) = posted (portAction c v) r ∧
      out (.inr (.inr ())) = checked (portAction c v) r :=
  ⟨rfl,issued v r (c.issue.run v),cleanSlot_run v r (c.issue.run v)⟩

theorem stage_cost (c : Processor s b B) :
    (stage c).gates = c.issue.gates+c.advance.gates+4*B+3 := by
  simp only [stage,Block.gates_thread,Block.gates_reindex,Block.gates,emitPorts,Block.gates_project,
    Block.gates_muxVector,cleanSlot,Block.gates_combine,zeroTest_cost]
  omega

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.stage_spec
