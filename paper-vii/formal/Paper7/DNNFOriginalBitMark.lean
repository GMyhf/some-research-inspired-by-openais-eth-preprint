import Paper7.DNNFOriginalBitScan

/-! Gate-level feasible-context marking. All child and root positions are
input words; every access uses the certified addressed bit selector. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream OrdinaryScan

abbrev ReachIn (A g n : ℕ) := (Bus A g ⊕ Fin g) ⊕ Fin n

def reachRow {A g : ℕ} (target i : Fin g) : Block (ReachIn A g i.val) Unit :=
  if i=target then .constant true else
    let atRow (p : GatePin A i.val) : ReachIn A g i.val := .inl (.inl (.inl ⟨i,p⟩))
    let rd (b : Bool) := readAt i.val (fun j => atRow (.child b j)) Sum.inr
    let sib (b : Bool) := readAt i.val (fun j => atRow (.child b j)) (fun u => .inl (.inr (down i u)))
    let left := Block.combine (· && ·) (rd false) (sib true)
    let right := Block.combine (· && ·) (rd true) (sib false)
    let conj := Block.combine (· || ·) left right
    let disj := Block.combine (· || ·) (rd false) (rd true)
    Block.combine (· && ·) (.input (atRow .branch)) (PackedLog.choose (.input (atRow .flag)) conj disj)

theorem reachRow_cost {A g : ℕ} (target i : Fin g) :
    (reachRow (A := A) target i).gates ≤ 6*(i.val*(addressWidth i.val+3)+1)+8 := by
  by_cases h : i=target
  · simp [reachRow,h,Block.gates]
  · simp [reachRow,h,readAt_cost]
    omega

theorem reachRow_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) (sat : Vector Bool g)
    (target i : Fin g) (read : Fin i.val→Bool) :
    (reachRow target i).run (Sum.elim (Sum.elim (dagPins names D) (fun j : Fin g => sat[j.val])) read) () =
      reachesStep D sat target i read := by
  let v := Sum.elim (Sum.elim (dagPins names D) (fun j : Fin g => sat[j.val])) read
  let p (z : GatePin (addressWidth m) i.val) : ReachIn (addressWidth m) g i.val := .inl (.inl (.inl ⟨i,z⟩))
  have row (z) : v (p z) = gatePins names (D.node i) z := rfl
  by_cases same : i=target
  · simp [reachRow,reachesStep,same,Block.run]
  cases atRow : D.node i with
  | const b => simp [reachRow,reachesStep,same,dagPins,gatePins,atRow]
  | lit k b => simp [reachRow,reachesStep,same,dagPins,gatePins,atRow]
  | branch op f =>
    have rd (s : Bool) := child_read names op f s p Sum.inr v (fun z => atRow ▸ row z)
    have sib (s : Bool) := child_read names op f s p (fun u => .inl (.inr (down i u))) v
      (fun z => atRow ▸ row z)
    change (reachRow target i).run v () = _
    simp only [reachRow,if_neg same,Block.run_combine,Block.run_input,PackedLog.choose_run,reachesStep,atRow]
    change (v (p .branch) && (if v (p .flag) then _ else _)) = _
    rw [row,row,atRow]
    cases op
    · simp only [gatePins,Bool.false_eq_true,if_false,Bool.true_and]
      rw [rd false,rd true]
      rfl
    · simp only [gatePins,↓reduceIte,Bool.true_and]
      rw [rd false,sib true,rd true,sib false]
      rfl

def column (A g : ℕ) (target : Fin g) := scanBlock (reachRow (A := A) target) g le_rfl

theorem column_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) (sat : Vector Bool g)
    (target : Fin g) :
    (column (addressWidth m) g target).run (Sum.elim (dagPins names D) (fun j : Fin g => sat[j.val])) =
      (fun i : Fin g => (reaches D sat target).flags[i.val]) := by
  funext i
  have eq : (fun (u : Fin g) prior => (reachRow target u).run
      (Sum.elim (Sum.elim (dagPins names D) (fun j : Fin g => sat[j.val])) prior) ()) = reachesStep D sat target :=
    funext (fun u => funext (reachRow_value names D sat target u))
  rw [column,scanBlock_value,eq]
  rfl

theorem column_cost (A g : ℕ) (target : Fin g) :
    (column A g target).gates ≤ g*(6*(g*(addressWidth g+3)+1)+8) := by
  apply scanBlock_cost
  intro i
  apply (reachRow_cost _ i).trans
  gcongr
  · exact i.isLt.le
  · exact width_mono i.isLt.le

def rootRead (A g : ℕ) := readAt g (I := (Bus A g ⊕ Fin g) ⊕ Fin g)
  (fun j => .inl (.inl (.inr j))) Sum.inr

def markBlock (A g : ℕ) : Block (Bus A g) (Fin g) :=
  (satBlock A g).thread (Block.vector g (fun i => (column A g i).thread (rootRead A g)))

theorem markBlock_value {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) (i : Fin g) :
    (markBlock (addressWidth m) g).run (dagPins names D) i = (mark D).flags[i.val] := by
  have sat : (satBlock (addressWidth m) g).run (dagPins names D) =
      (fun j : Fin g => (satisfiable D).flags[j.val]) := funext (satBlock_value names D)
  simp only [markBlock,Block.run_thread,Block.run_vector,sat,column_value]
  let env := Sum.elim (Sum.elim (dagPins names D) (fun j : Fin g => (satisfiable D).flags[j.val]))
    (fun j : Fin g => (reaches D (satisfiable D).flags i).flags[j.val])
  calc
    _ = env (.inr D.root) := readAt_run g (fun j => .inl (.inl (.inr j))) Sum.inr env D.root rfl
    _ = _ := by simp [env,mark]

theorem markBlock_live {V : Type} [DecidableEq V] {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g)
    (hd : D.Decomp) (i : Fin g) : (markBlock (addressWidth m) g).run (dagPins names D) i = true ↔ D.Live i := by
  rw [markBlock_value,mark_correct D hd]

def markPrice (g : ℕ) :=
  let R := g*(addressWidth g+3)+1
  g*(4*R+12) + g*(g*(6*R+8)+R)

theorem markBlock_cost (A g : ℕ) : (markBlock A g).gates ≤ markPrice g := by
  simp only [markBlock,Block.gates_thread,Block.gates_vector]
  apply Nat.add_le_add (satBlock_cost _ _)
  calc
    _ ≤ ∑ _i : Fin g, (g*(6*(g*(addressWidth g+3)+1)+8) + (g*(addressWidth g+3)+1)) :=
      Finset.sum_le_sum (fun i _ => by rw [rootRead,readAt_cost]; exact Nat.add_le_add_right (column_cost A g i) _)
    _ = _ := by simp

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.markBlock_live
#print axioms Paper7.DNNF.OrdinaryFile.Writer.markBlock_cost
