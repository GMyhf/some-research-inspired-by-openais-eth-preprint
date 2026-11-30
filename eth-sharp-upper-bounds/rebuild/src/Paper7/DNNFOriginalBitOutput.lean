import Paper7.DNNFOriginalBitProjection

/-! Compose the actual satisfiability/context scan, public-name projection,
row masks, and variable-length stream writer for an indexed d-DNNF. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream OrdinaryScan

def keeps (a g : ℕ) (prune : Bool) : Block (Bus a g) (Fin g) :=
  if prune then markBlock a g else (Block.constant true).project (fun _ => ())

def projectedBus (m n g : ℕ) (prune : Bool) : Block (Bus (addressWidth (m+n)) g) (Bus (addressWidth m) g) :=
  (keeps _ g prune).thread (Block.fork
    (dependentBank g _ (fun i => (projectRow m n i.val).reindex
      (Sum.elim (fun p => Sum.inl (Sum.inl ⟨i,p⟩)) (fun _ => Sum.inr i))))
    (.wire (fun j => Sum.inl (Sum.inr j))))

def selected {V W : Type} {g : ℕ} (prune : Bool) (D : DAG (V ⊕ W) g) :=
  if prune then projected D else D.project

theorem projectedBus_value {V W : Type} {m n g : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n)
    (D : DAG (V ⊕ W) g) (prune : Bool) :
    (projectedBus m n g prune).run (dagPins (joined e f) D) = dagPins e (selected prune D) := by
  let v := dagPins (joined e f) D
  let k := (keeps (addressWidth (m+n)) g prune).run v
  have K (i : Fin g) : k i = if prune then (mark D).flags[i.val] else true := by
    cases prune
    · rfl
    · exact markBlock_value (joined e f) D i
  funext p
  cases p with
  | inr j => cases prune <;> rfl
  | inl ip =>
    obtain ⟨i,p⟩ := ip
    change (dependentBank g (fun u => GatePin (addressWidth m) u.val) _).run (Sum.elim v k) ⟨i,p⟩ = _
    rw [dependentBank_run,Block.run_reindex]
    have R : (Sum.elim v k ∘ Sum.elim (fun q => Sum.inl (Sum.inl ⟨i,q⟩)) (fun _ : Unit => Sum.inr i)) =
        Sum.elim (gatePins (joined e f) (D.node i)) (fun _ => k i) := by
      funext z
      cases z <;> rfl
    rw [R,projectRow_value,K]
    cases prune
    · rfl
    · change gatePins e (if _ then _ else _) p = gatePins e (if _ then _ else _) p
      rfl

def rowPrice (m n g : ℕ) := 8*addressWidth (m+n)+3 + (8+2*addressWidth m+2*addressWidth g)

theorem projectedBus_cost (m n g : ℕ) (prune : Bool) :
    (projectedBus m n g prune).gates ≤ (if prune then markPrice g else 1) + g*rowPrice m n g := by
  unfold projectedBus
  simp only [Block.gates_thread,Block.gates,dependentBank_cost,Block.gates_reindex,add_zero]
  apply Nat.add_le_add
  · cases prune
    · exact le_rfl
    · exact markBlock_cost _ _
  · calc
      _ ≤ ∑ _i : Fin g,rowPrice m n g := Finset.sum_le_sum (fun i _ =>
        (projectRow_cost m n i.val).trans (by unfold rowPrice; have := width_mono i.isLt.le; omega))
      _ = _ := by simp

abbrev WriteBus (a g : ℕ) := ((i : Fin g) × (Slot a i.val × Bool)) ⊕ Fin (addressWidth g)

def writerBus (a g : ℕ) : Block (Bus a g) (WriteBus a g) :=
  .fork (dependentBank g _ (fun i => (gateWriter a i.val).reindex (fun p => .inl ⟨i,p⟩))) (.wire Sum.inr)

theorem writerBus_cost (a g : ℕ) : (writerBus a g).gates=3*g := by
  simp [writerBus,Block.gates,dependentBank_cost,gateWriter_cost,Nat.mul_comm]

def packRows (a : ℕ) : (g : ℕ) → ((i : Fin g)→Slot a i.val × Bool→ Bool) → List PairBit
  | 0,_ => []
  | g+1,v => packRows a g (fun i => v i.castSucc) ++ packet (v (Fin.last g))

def pack (a g : ℕ) (w : WriteBus a g→Bool) : List PairBit :=
  enable true (header.bits g) ++ packRows a g (fun i p => w (.inl ⟨i,p⟩)) ++
    enable true (List.ofFn (fun j => w (.inr j)))

theorem packRows_value {V : Type} {m : ℕ} (names : V ≃ Fin m) (g : ℕ) (G : Rows V g) :
    packRows (addressWidth m) g (fun i => (gateWriter _ _).run (gatePins names (G i))) = rowPackets names g G := by
  induction g with
  | zero => rfl
  | succ g ih =>
    exact congrArg (fun xs => xs ++ oneGate names (G (Fin.last g))) (ih (fun i => G i.castSucc))

theorem pack_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :
    pack (addressWidth m) g ((writerBus _ _).run (dagPins names D)) = filePacket names D := by
  have H (i : Fin g) (p : Slot (addressWidth m) i.val × Bool) :
      (writerBus _ _).run (dagPins names D) (.inl ⟨i,p⟩) = (gateWriter _ _).run (gatePins names (D.node i)) p := by
    change (dependentBank g (fun u => Slot (addressWidth m) u.val × Bool) _).run _ ⟨i,p⟩ = _
    rw [dependentBank_run]
    rfl
  simp only [pack,H,packRows_value,filePacket]
  rfl

def outputBlock (m n g : ℕ) (prune : Bool) := Block.seq (projectedBus m n g prune) (writerBus _ _)

def output {m n g : ℕ} (prune : Bool) (v : Bus (addressWidth (m+n)) g → Bool) :=
  write (pack (addressWidth m) g ((outputBlock m n g prune).run v)) []

theorem output_exact {V W : Type} {m n g : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n)
    (D : DAG (V ⊕ W) g) (prune : Bool) :
    (output (m := m) (n := n) prune (dagPins (joined e f) D)).1 =
      (file ((address m).via e)).bits ⟨g, selected prune D⟩ := by
  change emit (pack _ _ ((writerBus _ _).run ((projectedBus m n g prune).run _))) [] = _
  rw [projectedBus_value,pack_value,writer_exact]

theorem output_cost {V W : Type} {m n g : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n)
    (D : DAG (V ⊕ W) g) (prune : Bool) :
    (outputBlock m n g prune).gates + (output (m := m) (n := n) prune (dagPins (joined e f) D)).2 ≤
      (if prune then markPrice g else 1) + g*rowPrice m n g + 3*g + 3*bitsBound g (addressWidth m) := by
  change (projectedBus m n g prune).gates + (writerBus _ _).gates +
    (write (pack _ _ ((writerBus _ _).run ((projectedBus m n g prune).run _))) []).2 ≤ _
  rw [writerBus_cost,projectedBus_value,pack_value]
  exact Nat.add_le_add (Nat.add_le_add_right (projectedBus_cost ..) _) (writer_cost ..)

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.output_exact
#print axioms Paper7.DNNF.OrdinaryFile.Writer.output_cost
