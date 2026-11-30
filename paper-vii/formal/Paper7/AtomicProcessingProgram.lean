import Paper7.AtomicProcessingSuffix

/-! Complete multiword decode and shared Boolean suffix, starting from only the
printed bits of canonical integers. Public extension by zero here acts once
on original integers. Every subsequent change of word width is a projection
or a legal quotient of the existing finite word. -/
namespace Paper7.AtomicProcessing
open WordSimulation SharedCircuit BinaryPanel

def originalWidth (w q : ℕ) : Block (Fin w) (Fin q) :=
  ((Block.fork (.wire id) (.constant false)) : Block (Fin w) (Fin w ⊕ Unit)).project
    (fun i => if h : i.val<w then .inl ⟨i.val,h⟩ else .inr ())

theorem original_value (w q x : ℕ) (hx : x<2^w) :
    (originalWidth w q).run (enc w x) = enc q x := by
  funext i
  change Sum.elim (enc w x) (fun _ : Unit => false)
    (if h : i.val<w then .inl (⟨i.val,h⟩ : Fin w) else .inr ()) = _
  by_cases h : i.val<w
  · rw [dif_pos h]
    change (BitVec.ofInt w (x:ℤ)).getLsbD i.val=(BitVec.ofInt q (x:ℤ)).getLsbD i.val
    simp only [BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,decide_eq_true h,decide_eq_true i.isLt]
  · rw [dif_neg h]
    have hz := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    change false=(BitVec.ofInt q (x:ℤ)).getLsbD i.val
    simp only [BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,hz,Bool.and_false]

theorem original_width_cost (w q : ℕ) : (originalWidth w q).gates=1 := rfl

abbrev Address (r w : ℕ) := Fin r × Fin w

def bank (r w p : ℕ) : Block (Address r w) (Address r w × Fin p) :=
  let ss := layout w
  let words := parallel r (fun i : Fin r =>
    Block.seq (.wire (fun j : Fin w => (i,j))) (.seq (originalWidth w (inputWidth p ss)) (decode p ss)))
  words.project (fun a => (a.1.1,(Fin.cast (layout_sum w).symm a.1.2,a.2)))

theorem bank_values (r w p : ℕ) (x : Fin r→ℕ) (fit : ∀i,x i<2^w) :
    (bank r w p).run (fun a => enc w (x a.1) a.2) =
    fun a => enc p (((x a.1.1).testBit a.1.2.val).toNat : ℤ) a.2 := by
  funext ⟨⟨i,j⟩,b⟩
  rw [bank,Block.run_project,parallel_run]
  change (decode p (layout w)).run ((originalWidth w _).run (enc w (x i))) (_,b)=_
  rw [original_value _ _ _ (fit i),decode_correct]
  rfl

theorem bank_cost (r w p : ℕ) : (bank r w p).gates ≤ r*(1+decoderFee (inputWidth p (layout w)) (layout w)) := by
  rw [bank,Block.gates_project,parallel_cost]
  simp only [Block.gates,Nat.zero_add,original_width_cost,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (decode_cost _ _ _ le_rfl) _)

def simulate {r w n : ℕ} (p : ℕ) (P : Program (BoolGate (Address r w)) n) :=
  Block.seq (bank r w p) (suffix p P)

theorem simulate_values {r w n : ℕ} (p : ℕ) (P : Program (BoolGate (Address r w)) n)
    (x : Fin r→ℕ) (fit : ∀i,x i<2^w) (j : Fin n) (i : Fin p) :
    (simulate p P).run (fun a => enc w (x a.1) a.2) (.inr j,i) =
      enc p ((P.run (BoolGate.interpret (fun a => (x a.1).testBit a.2.val)) j).toNat : ℤ) i := by
  rw [simulate,Block.run,bank_values _ _ _ _ fit]
  exact congrFun (suffix_values p P (fun a => (x a.1).testBit a.2.val)) (.inr j,i)

def priceEnvelope (w q : ℕ) :=
  let s := w+1
  let g := gateBudget q
  (s+1)*(2+3*s*g)+(2+(s+1)*s*(s*(q+4)+q*(6*s+3)+2)*g)

theorem block_price_envelope {w q s : ℕ} (hw : 0<w) (hs : s∈layout w) :
    PermissionBlockCircuit.price s q ≤ priceEnvelope w q := by
  have hp : 2^s≤w+1 := (Nat.pow_le_pow_right (by decide) (layout_small w hs)).trans (chunk_power w hw)
  have hsmall : s≤w+1 := Nat.lt_two_pow_self.le.trans hp
  unfold PermissionBlockCircuit.price priceEnvelope; dsimp only
  gcongr

theorem polynomial_work {r w n : ℕ} (p : ℕ) (P : Program (BoolGate (Address r w)) n) :
    let q := inputWidth p (layout w)
    (simulate p P).gates ≤ r*(1+(w/chunk w+1)*priceEnvelope w q)+n*(p+2*gateBudget p) := by
  dsimp only
  apply Nat.add_le_add _ (suffix_cost p P)
  apply (bank_cost r w p).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  let q := inputWidth p (layout w)
  have each {ss : List ℕ} (h : ∀s∈ss,PermissionBlockCircuit.price s q≤priceEnvelope w q) :
      decoderFee q ss≤ss.length*priceEnvelope w q := by
    induction ss with
    | nil => simp [decoderFee]
    | cons a ss ih =>
      rw [decoderFee,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (ss.length*_)]
      exact Nat.add_le_add (h _ (by simp)) (ih (fun s hs => h s (by simp [hs])))
  have hmem (s : ℕ) (hs : s∈layout w) : PermissionBlockCircuit.price s q≤priceEnvelope w q := by
    by_cases hw : 0<w
    · exact block_price_envelope hw hs
    · have hz : w=0 := by omega
      simp [hz,layout,chunk] at hs
  exact (each hmem).trans (Nat.mul_le_mul_right _ (layout_length w))

end Paper7.AtomicProcessing
