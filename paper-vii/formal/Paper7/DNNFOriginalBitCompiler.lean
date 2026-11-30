import Paper7.DNNFOriginalBitCell

/-! Concrete bit compilation of the entire indexed nice decomposition,
followed by optional live pruning and the ordinary output file writer.
No gate record, child-state index, or final gate address is supplied. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream

def zeroRow (w : ℕ) : Fin (2^w) := ⟨0,Nat.two_pow_pos w⟩

theorem zero_code {V : Type} {N w : ℕ} (T : Nice V N) (hw : ∀ i,(T.bag i).card≤w) (t : Fin N) :
    T.rowCode hw t (fun _ => false) = zeroRow w := by
  apply valueBits_inj w
  funext h
  simp only [valueBits,zeroRow,Nat.zero_testBit,encode_digit]
  split <;> rfl

def rootBit {a N w : ℕ} (j : ℕ) : Block (NicePin a N w) Unit :=
  selectNode N NicePin.root (fun t => .constant (addressBit t (zeroRow w) .result j))

theorem rootBit_value {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) (j : ℕ) :
    (rootBit j).run (nicePins e T hw) () = (T.table hw).dag.root.val.testBit j := by
  rw [rootBit,selectNode_value N NicePin.root _ (nicePins e T hw) T.root rfl]
  change addressBit T.root (zeroRow w) .result j = addressBit T.root (T.rowCode hw T.root _) .result j
  rw [zero_code]

def normalizeGate {a N w : ℕ} (x : Fin (N*2^w*5)) : Block (NicePin a N w) (GatePin a x.val) :=
  let row := (addrCode N w).symm x
  gateBank a x.val (cellFields row.1.1 row.1.2 row.2)

def niceBlock (a N w : ℕ) : Block (NicePin a N w) (Bus a (N*2^w*5)) :=
  .fork (dependentBank _ _ (normalizeGate (N := N) (w := w))) (Block.vector _ (fun j => rootBit j.val))

theorem niceBlock_value {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) :
    (niceBlock (addressWidth m) N w).run (nicePins e T hw) = dagPins e (T.table hw).dag := by
  funext p
  cases p with
  | inr j => exact (Block.run_vector ..).trans (rootBit_value e T hw j.val)
  | inl pair_ =>
    obtain ⟨x,p⟩ := pair_
    obtain ⟨z,rfl⟩ := (addrCode N w).surjective x
    obtain ⟨⟨i,k⟩,part⟩ := z
    change (dependentBank _ (fun u => GatePin (addressWidth m) u.val) _).run _ ⟨_,p⟩ = _
    rw [dependentBank_run]
    simp only [normalizeGate,Equiv.symm_apply_apply,gateBank_run,cellFields_value]
    change packedGate e (fun z => ((addrCode N w) z).val) (T.cell hw (entry i k part)) p =
      gatePins e ((T.table hw).body ((T.table hw).code (entry i k part))) p
    rw [GateTable.body_code,pack_bodyAt]
    rfl

theorem gateBank_bound {I : Type} (a s : ℕ) (f : GatePin a s→Block I Unit) (P : ℕ)
    (limit : ∀ q,(f q).gates≤P) : (gateBank a s f).gates ≤ (3+a+2*addressWidth s)*P := by
  have sum {b : ℕ} (p : Fin b→GatePin a s) : (∑ j,(f (p j)).gates) ≤ b*P := by
    calc
      _ ≤ ∑ _j : Fin b, P := Finset.sum_le_sum (fun j _ => limit (p j))
      _ = _ := by simp
  rw [gateBank_cost]
  have q0 := limit .nonConstant
  have q1 := limit .branch
  have q2 := limit .flag
  have l := sum GatePin.label
  have left := sum (GatePin.child false)
  have right := sum (GatePin.child true)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

def nicePrice (a N w : ℕ) :=
  let g := N*2^w*5
  g*((3+a+2*addressWidth g)*fieldPrice a N w) + addressWidth g*(N*(addressWidth N+4)+1)

theorem niceBlock_cost (a N w : ℕ) : (niceBlock a N w).gates ≤ nicePrice a N w := by
  let g := N*2^w*5
  let P := fieldPrice a N w
  let Q := (3+a+2*addressWidth g)*P
  have one (i : Fin g) : (normalizeGate (a := a) (N := N) (w := w) i).gates ≤ Q := by
    apply (gateBank_bound a i.val _ P (fun q => cellFields_cost _ _ _ q)).trans
    apply Nat.mul_le_mul_right P
    have hi := width_mono i.isLt.le
    omega
  have root (j : Fin (addressWidth g)) : (rootBit (a := a) (N := N) (w := w) j.val).gates ≤ N*(addressWidth N+4)+1 := by
    exact selectNode_cost _ _ _ 1 (fun _ => le_rfl)
  unfold niceBlock nicePrice
  rw [Block.gates,dependentBank_cost,Block.gates_vector]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _i : Fin g, Q := Finset.sum_le_sum (fun i _ => one i)
      _ = _ := by simp [g,Q,P]
  · calc
      _ ≤ ∑ _j : Fin (addressWidth g), (N*(addressWidth N+4)+1) := Finset.sum_le_sum (fun j _ => root j)
      _ = _ := by simp [g]

def compiler (m n N w : ℕ) (prune : Bool) :=
  Block.seq (niceBlock (addressWidth (m+n)) N w) (outputBlock m n (N*2^w*5) prune)

def compileBits {m n N w : ℕ} (prune : Bool) (v : NicePin (addressWidth (m+n)) N w→Bool) :=
  write (pack (addressWidth m) (N*2^w*5) ((compiler m n N w prune).run v)) []

theorem compileBits_exact {V W : Type} [DecidableEq V] [DecidableEq W] {m n N w : ℕ}
    (e : V ≃ Fin m) (f : W ≃ Fin n) (T : Nice (V ⊕ W) N) (hw : ∀ i,(T.bag i).card≤w) (prune : Bool) :
    (compileBits (m := m) (n := n) prune (nicePins (joined e f) T hw)).1 =
      (file ((address m).via e)).bits ⟨N*2^w*5,selected prune (T.table hw).dag⟩ := by
  change (output (m := m) (n := n) prune ((niceBlock _ N w).run _)).1 = _
  rw [niceBlock_value,output_exact]

theorem compileBits_cost {V W : Type} [DecidableEq V] [DecidableEq W] {m n N w : ℕ}
    (e : V ≃ Fin m) (f : W ≃ Fin n) (T : Nice (V ⊕ W) N) (hw : ∀ i,(T.bag i).card≤w) (prune : Bool) :
    let g := N*2^w*5
    (compiler m n N w prune).gates + (compileBits (m := m) (n := n) prune (nicePins (joined e f) T hw)).2 ≤
      nicePrice (addressWidth (m+n)) N w +
        ((if prune then markPrice g else 1)+g*rowPrice m n g+3*g+3*bitsBound g (addressWidth m)) := by
  dsimp only
  change (niceBlock _ N w).gates + (outputBlock m n _ prune).gates +
      (output (m := m) (n := n) prune ((niceBlock _ N w).run _)).2 ≤ _
  rw [niceBlock_value,Nat.add_assoc]
  exact Nat.add_le_add (niceBlock_cost ..) (output_cost ..)

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.niceBlock_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.compileBits_exact
#print axioms Paper7.DNNF.OrdinaryFile.Writer.compileBits_cost
