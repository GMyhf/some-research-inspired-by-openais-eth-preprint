import Paper7.DNNFOriginalBitRead
import Paper7.WordMemoryVerifier

/-! A row-by-row bit circuit keeps earlier results on proper named wires.
It reads varying DAG child pointers from the actual gate data and agrees
with the original indexed Boolean scan at every gate. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream OrdinaryScan

def scanBlock {I : Type} {g : ℕ} (step : (i : Fin g) → Block (I ⊕ Fin i.val) Unit) :
    (n : ℕ) → n≤g → Block I (Fin n)
  | 0,_ => .wire Fin.elim0
  | n+1,h =>
    let prev := scanBlock step n (by omega)
    prev.thread ((Block.fork (.wire Sum.inr) (step ⟨n,h⟩)).project
      (fun i => if lt : i.val<n then .inl ⟨i.val,lt⟩ else .inr ()))

theorem scanBlock_value {I : Type} {g : ℕ} (step : (i : Fin g) → Block (I ⊕ Fin i.val) Unit)
    (v : I→Bool) (n : ℕ) (fit : n≤g) (i : Fin n) :
    (scanBlock step n fit).run v i = (scan (fun u prior => (step u).run (Sum.elim v prior) ()) n fit).flags[i.val] := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let prev := scan (fun u prior => (step u).run (Sum.elim v prior) ()) n (by omega)
    have eq : (scanBlock step n (by omega)).run v = (fun j => prev.flags[j.val]) := funext (ih _)
    by_cases lt : i.val<n
    · simp only [scanBlock,Block.run_thread,Block.run_project,dif_pos lt,Block.run,Sum.elim_inl,scan,
        Vector.getElem_push_lt lt]
      exact ih _ ⟨i.val,lt⟩
    · obtain ⟨z,hz⟩ := i
      obtain rfl : z=n := by simpa using (show z=n by change ¬z<n at lt; omega)
      simp only [scanBlock,Block.run_thread,Block.run_project,Nat.lt_irrefl,↓reduceDIte,Block.run,Sum.elim_inr,
        scan,Vector.getElem_push_eq]
      rw [eq]

theorem scanBlock_cost {I : Type} {g : ℕ} (step : (i : Fin g) → Block (I ⊕ Fin i.val) Unit)
    (P : ℕ) (price : ∀ i,(step i).gates≤P) (n : ℕ) (h : n≤g) : (scanBlock step n h).gates ≤ n*P := by
  induction n with
  | zero => simp [scanBlock,Block.gates]
  | succ n ih =>
    simp only [scanBlock,Block.gates_thread,Block.gates_project,Block.gates,zero_add,Nat.succ_mul n]
    exact Nat.add_le_add (ih (by omega)) (price _)

abbrev Bus (A g : ℕ) := ((i : Fin g) × GatePin A i.val) ⊕ Fin (addressWidth g)

def dagPins {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) : Bus (addressWidth m) g → Bool
  | .inl ⟨i,p⟩ => gatePins names (D.node i) p
  | .inr j => addressBits D.root j

def satRow {A g : ℕ} (i : Fin g) : Block (Bus A g ⊕ Fin i.val) Unit :=
  let atRow (p : GatePin A i.val) : Bus A g ⊕ Fin i.val := .inl (.inl ⟨i,p⟩)
  let rd (b : Bool) := readAt i.val (fun j => atRow (.child b j)) Sum.inr
  let andGate := Block.combine (· && ·) (rd false) (rd true)
  let orGate := Block.combine (· || ·) (rd false) (rd true)
  PackedLog.choose (.input (atRow .nonConstant))
    (PackedLog.choose (.input (atRow .branch))
      (PackedLog.choose (.input (atRow .flag)) andGate orGate) (.constant true))
    (.input (atRow .flag))

theorem satRow_cost {A g : ℕ} (i : Fin g) :
    (satRow (A := A) i).gates = 4*(i.val*(addressWidth i.val+3)+1)+12 := by
  simp [satRow,readAt_cost,Block.gates]
  ring

theorem child_read {V I : Type} {m n : ℕ} (names : V ≃ Fin m) (op : Bool) (f : Bool→Fin n)
    (side : Bool) (p : GatePin (addressWidth m) n→I) (u : Fin n→I) (v : I→Bool)
    (row : ∀ j,v (p j) = gatePins names (.branch op f) j) :
    (readAt n (fun j => p (.child side j)) u).run v () = v (u (f side)) := by
  apply readAt_run
  funext j
  exact row (.child side j)

theorem satRow_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) (i : Fin g)
    (read : Fin i.val→Bool) :
    (satRow i).run (Sum.elim (dagPins names D) read) () = satStep D i read := by
  let v := Sum.elim (dagPins names D) read
  let p (z : GatePin (addressWidth m) i.val) : Bus (addressWidth m) g ⊕ Fin i.val := .inl (.inl ⟨i,z⟩)
  have row (z) : v (p z) = gatePins names (D.node i) z := rfl
  cases atRow : D.node i with
  | const b => simp [satRow,dagPins,gatePins,atRow,satStep]
  | lit k b => simp [satRow,Block.run,dagPins,gatePins,atRow,satStep]
  | branch op f =>
    have rd (s : Bool) := child_read names op f s p Sum.inr v (fun z => atRow ▸ row z)
    change (satRow i).run v () = _
    simp only [satRow,PackedLog.choose_run,Block.run_input,Block.run_combine,satStep,atRow]
    change (if v (p .nonConstant) then (if v (p .branch) then
      (if v (p .flag) then _ else _) else _) else _) = _
    rw [row,row,row,atRow]
    cases op <;> simp [gatePins,rd,v,p]

def satBlock (A g : ℕ) := scanBlock (satRow (A := A) (g := g)) g le_rfl

theorem satBlock_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) (i : Fin g) :
    (satBlock (addressWidth m) g).run (dagPins names D) i = (satisfiable D).flags[i.val] := by
  have eq : (fun (u : Fin g) prior => (satRow u).run (Sum.elim (dagPins names D) prior) ()) = satStep D :=
    funext (fun u => funext (satRow_value names D u))
  rw [satBlock,scanBlock_value,eq]
  rfl

theorem satBlock_cost (A g : ℕ) :
    (satBlock A g).gates ≤ g*(4*(g*(addressWidth g+3)+1)+12) := by
  apply scanBlock_cost
  intro i
  rw [satRow_cost]
  gcongr
  · exact i.isLt.le
  · exact width_mono i.isLt.le

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.satBlock_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.satBlock_cost
