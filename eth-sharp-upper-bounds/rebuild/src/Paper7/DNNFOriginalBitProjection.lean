import Paper7.DNNFOriginalBitMark

/-! Gate-by-gate witness deletion on the numbered record bus. Public and
hidden names occupy consecutive intervals, tested by a real binary
comparator. Masking also clears unused payload bits and preserves ordered
child pointers. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream OrdinaryScan

def joined {V W : Type} {m n : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n) : (V ⊕ W) ≃ Fin (m+n) :=
  (e.sumCongr f).trans finSumFinEquiv

@[simp] theorem joined_left {V W : Type} {m n : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n) (x : V) :
    (joined e f (.inl x)).val=(e x).val := rfl

@[simp] theorem joined_right {V W : Type} {m n : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n) (x : W) :
    (joined e f (.inr x)).val=m+(f x).val := by simp [joined]

def threshold {I : Type} (a m : ℕ) (src : Fin a→I) : Block I Unit :=
  if m<2^a then
    (Block.fork (.constant false) (.constant true)).thread
      (Extra.compare (fun j => Sum.inl (src j)) (fun j => Sum.inr (if m.testBit j.val then .inr () else .inl ())))
  else .constant true

theorem threshold_cost {I : Type} (a m : ℕ) (src : Fin a→I) :
    (threshold a m src).gates ≤ 8*a+3 := by
  unfold threshold
  split
  · simp only [Block.gates_thread,Block.gates]
    have h := Extra.compare_cost (fun j => Sum.inl (src j) : Fin a → I ⊕ (Unit ⊕ Unit))
      (fun j => Sum.inr (if m.testBit j.val then .inr () else .inl ()))
    omega
  · simp [Block.gates]

theorem threshold_value {I : Type} (a m x : ℕ) (src : Fin a→I) (v : I→Bool)
    (fit : x<2^a) (val : ∀ j, v (src j) = x.testBit j.val) :
    (threshold a m src).run v () = decide (x<m) := by
  unfold threshold
  split
  next h =>
    let u : (I ⊕ (Unit ⊕ Unit)) → Bool := Sum.elim v (Sum.elim (fun _ => false) (fun _ => true))
    let l : Fin a → I ⊕ (Unit ⊕ Unit) := fun j => .inl (src j)
    let r : Fin a → I ⊕ (Unit ⊕ Unit) := fun j => .inr (if m.testBit j.val then .inr () else .inl ())
    change (Extra.compare l r).run u () = _
    have leq : bitWord (u ∘ l) = BitVec.ofNatLT x fit := by
      apply BitVec.eq_of_getLsbD_eq
      intro j jlt
      exact (bitWord_digit (u ∘ l) ⟨j,jlt⟩).trans (val ⟨j,jlt⟩)
    have req : bitWord (u ∘ r) = BitVec.ofNatLT m h := by
      apply BitVec.eq_of_getLsbD_eq
      intro j jlt
      rw [bitWord_digit (u ∘ r) ⟨j,jlt⟩,BitVec.getLsbD_ofNatLT]
      cases hbit : m.testBit j <;> simp [u,r,hbit]
    rw [Extra.compare_correct,leq,req,BitVec.ult_eq_decide]
    rfl
  next h =>
    have : x<m := by omega
    simp [Block.run,this]

/-- A circuit bank allows the port type to depend on the row number. -/
def dependentBank {I : Type} : (g : ℕ) → (O : Fin g→Type) →
    ((i : Fin g)→Block I (O i)) → Block I ((i : Fin g) × O i)
  | 0,_,_ => .wire (fun z => Fin.elim0 z.1)
  | g+1,O,f =>
    (Block.fork (f 0) (dependentBank g (fun i => O i.succ) (fun i => f i.succ))).project
      (fun z => Fin.cases (motive := fun i => O i → O 0 ⊕ ((j : Fin g) × O j.succ))
        Sum.inl (fun i p => Sum.inr ⟨i,p⟩) z.1 z.2)

theorem dependentBank_run {I : Type} (g : ℕ) (O : Fin g→Type)
    (f : (i : Fin g)→Block I (O i)) (v : I→Bool) (i : Fin g) (p : O i) :
    (dependentBank g O f).run v ⟨i,p⟩ = (f i).run v p := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    refine Fin.cases (motive := fun i => ∀ p : O i, (dependentBank (g+1) O f).run v ⟨i,p⟩ = (f i).run v p) ?_ (fun j => ?_) i p
    · intro x
      rfl
    · intro x
      exact ih (fun u => O u.succ) (fun u => f u.succ) j x

theorem dependentBank_cost {I : Type} (g : ℕ) (O : Fin g→Type)
    (f : (i : Fin g)→Block I (O i)) :
    (dependentBank g O f).gates = ∑ i,(f i).gates := by
  induction g with
  | zero => simp [dependentBank,Block.gates]
  | succ g ih => rw [dependentBank,Block.gates_project,Block.gates,ih,Fin.sum_univ_succ]

def gateBank {I : Type} (a n : ℕ) (f : GatePin a n→Block I Unit) : Block I (GatePin a n) :=
  (Block.fork (f .nonConstant) (Block.fork (f .branch) (Block.fork (f .flag)
    (Block.fork (Block.vector a (fun j => f (.label j)))
      (Block.fork (Block.vector _ (fun j => f (.child false j))) (Block.vector _ (fun j => f (.child true j)))))))).project
    (fun p => match p with
    | .nonConstant => .inl ()
    | .branch => .inr (.inl ())
    | .flag => .inr (.inr (.inl ()))
    | .label j => .inr (.inr (.inr (.inl j)))
    | .child false j => .inr (.inr (.inr (.inr (.inl j))))
    | .child true j => .inr (.inr (.inr (.inr (.inr j)))))

theorem gateBank_run {I : Type} (a n : ℕ) (f : GatePin a n→Block I Unit) (v : I→Bool) (p) :
    (gateBank a n f).run v p = (f p).run v () := by
  cases p with
  | child b j => cases b <;> simp [gateBank,Block.run]
  | _ => simp [gateBank,Block.run]

theorem gateBank_cost {I : Type} (a n : ℕ) (f : GatePin a n→Block I Unit) :
    (gateBank a n f).gates = (f .nonConstant).gates + ((f .branch).gates + ((f .flag).gates +
      ((∑ j,(f (.label j)).gates) + ((∑ j,(f (.child false j)).gates) + (∑ j,(f (.child true j)).gates))))) := by
  simp [gateBank,Block.gates]

abbrev KeepIn (a s : ℕ) := GatePin a s ⊕ Unit

def projectFields (m n s : ℕ) (p : GatePin (addressWidth m) s) : Block (KeepIn (addressWidth (m+n)) s ⊕ Unit) Unit :=
  let field (q : GatePin (addressWidth (m+n)) s) := Block.input (Sum.inl (Sum.inl q) : KeepIn _ _ ⊕ Unit)
  let keep := Block.input (Sum.inl (Sum.inr ()) : KeepIn (addressWidth (m+n)) s ⊕ Unit)
  let externalBit := Block.input (Sum.inr () : KeepIn (addressWidth (m+n)) s ⊕ Unit)
  let yes := Block.combine (· && ·)
  let either := Block.combine (· || ·)
  match p with
  | .nonConstant => yes keep (yes (field .nonConstant) (either (field .branch) externalBit))
  | .branch => yes keep (field .branch)
  | .flag => yes keep (either (field .flag) (yes (field .nonConstant)
      (Block.combine (fun a b => !a && !b) (field .branch) externalBit)))
  | .label j => yes keep (yes externalBit (field (.label ⟨j.val,j.isLt.trans_le (width_mono (Nat.le_add_right m n))⟩)))
  | .child b j => yes keep (field (.child b j))

def projectRow (m n s : ℕ) : Block (KeepIn (addressWidth (m+n)) s) (GatePin (addressWidth m) s) :=
  (threshold (addressWidth (m+n)) m (fun j => Sum.inl (.label j))).thread
    (gateBank _ s (projectFields m n s))

theorem projectRow_cost (m n s : ℕ) :
    (projectRow m n s).gates ≤ 8*addressWidth (m+n)+3 + (8+2*addressWidth m+2*addressWidth s) := by
  unfold projectRow
  rw [Block.gates_thread,gateBank_cost]
  apply Nat.add_le_add (threshold_cost ..)
  simp [projectFields]
  omega

theorem projectRow_value {V W : Type} {m n s : ℕ} (e : V ≃ Fin m) (f : W ≃ Fin n)
    (G : Gate (V ⊕ W) (Fin s)) (keep : Bool) (p : GatePin (addressWidth m) s) :
    (projectRow m n s).run (Sum.elim (gatePins (joined e f) G) (fun _ => keep)) p =
      gatePins e (if keep then G.forget else .const false) p := by
  let v := Sum.elim (gatePins (joined e f) G) (fun _ : Unit => keep)
  let ext := (threshold (addressWidth (m+n)) m (fun j => Sum.inl (.label j))).run v ()
  have compute (z : V ⊕ W) (b : Bool) (hg : G=.lit z b) : ext = decide ((joined e f z).val<m) := by
    apply threshold_value
    · exact (joined e f z).isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) _)
    · intro j
      simp [v,hg,gatePins]
  change (projectRow m n s).run v p = _
  simp only [projectRow,Block.run_thread,gateBank_run]
  cases hg : G with
  | const b =>
    cases keep <;> cases p <;> simp [projectFields,v,hg,gatePins,Gate.forget]
  | branch op ptr =>
    cases keep <;> cases p <;> simp [projectFields,v,hg,gatePins,Gate.forget]
  | lit z b =>
    have E := compute z b hg
    cases z with
    | inl x =>
      have H : ext = true := by simpa [Fin.isLt] using E
      cases keep <;> cases p <;> simp [projectFields,v,hg,gatePins,Gate.forget,ext] at H ⊢ <;> simp_all
    | inr y =>
      have H : ext = false := by simpa using E
      cases keep <;> cases p <;> simp [projectFields,v,hg,gatePins,Gate.forget,ext] at H ⊢ <;> simp_all

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.projectRow_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.projectRow_cost
