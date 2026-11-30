import Paper7.AlgebraPermissionDecoderCircuit

/-! The original Fermat-chart decoder at the logarithmic block scale, including
the exact short final block. Its numerical shift instructions all have the
legal numerator proved in PermissionBlockFeatures.legal. -/
namespace Paper7.AtomicProcessing
open PermissionBlockFeatures PermissionResidueCircuit WordSimulation
open BinaryPanel (enc)

def chunk (w : ℕ) := max 1 (Nat.log 2 (w+1))

def layout (w : ℕ) : List ℕ :=
  List.replicate (w/chunk w) (chunk w) ++
    (if w%chunk w=0 then [] else [w%chunk w])

theorem chunk_pos (w : ℕ) : 0 < chunk w := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)

theorem layout_sum (w : ℕ) : (layout w).sum = w := by
  have h := Nat.mod_add_div w (chunk w)
  rw [layout, List.sum_append, List.sum_replicate_nat]
  split <;> simp_all [Nat.mul_comm]
  omega

theorem layout_length (w : ℕ) : (layout w).length ≤ w/chunk w+1 := by
  rw [layout, List.length_append, List.length_replicate]
  split <;> simp

theorem layout_small (w : ℕ) {s : ℕ} (hs : s∈layout w) : s≤chunk w := by
  rcases List.mem_append.mp hs with hh|hh
  · exact (List.mem_replicate.mp hh).2.le
  · split at hh <;> simp_all
    exact (Nat.mod_lt _ (chunk_pos w)).le

theorem chunk_power (w : ℕ) (hw : 0<w) : 2^(chunk w)≤w+1 := by
  have h : 1 ≤ Nat.log 2 (w+1) := Nat.le_log_of_pow_le (by decide) (by simpa using hw)
  simpa only [chunk, max_eq_right h] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero w)

def inputWidth (p : ℕ) : List ℕ → ℕ
  | [] => p
  | s::ss => inputWidth p ss + cap s

theorem output_le (p : ℕ) (ss : List ℕ) : p ≤ inputWidth p ss := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih => exact ih.trans (Nat.le_add_right ..)

theorem input_bound (p : ℕ) (ss : List ℕ) (A : ℕ) (ha : ∀s∈ss,cap s≤A) :
    inputWidth p ss ≤ p+ss.length*A := by
  induction ss with
  | nil => simp [inputWidth]
  | cons s ss ih =>
    have h := ih (fun a h => ha a (by simp [h]))
    have hb := ha s (by simp)
    simp only [inputWidth, List.length_cons, Nat.succ_mul]
    omega

theorem starting_precision (p w : ℕ) :
    inputWidth p (layout w) ≤ p+(w/chunk w+1)*(w+1) := by
  by_cases hz : w=0
  · subst w; simp [layout,chunk,inputWidth]
  have bound {s : ℕ} (hs : s∈layout w) : cap s≤w+1 :=
    (Nat.sub_le ..).trans ((Nat.pow_le_pow_right (by decide : 0<2) (layout_small w hs)).trans
      (chunk_power w (by omega)))
  exact (input_bound p (layout w) _ (fun _ h => bound h)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (layout_length w)) _)

abbrev DigitPort (p : ℕ) (ss : List ℕ) := Fin ss.sum × Fin p

def splitPort {p s : ℕ} {ss : List ℕ} (i : DigitPort p (s::ss)) :
    (Fin s × Fin p) ⊕ DigitPort p ss :=
  if h : i.1.val<s then .inl (⟨i.1.val,h⟩,i.2)
  else .inr (⟨i.1.val-s, by have hh := i.1.isLt; simp only [List.sum_cons] at hh; omega⟩,i.2)

def decode (p : ℕ) : (ss : List ℕ) → Block (Fin (inputWidth p ss)) (DigitPort p ss)
  | [] => .wire (fun i => i.1.elim0)
  | s::ss =>
    let k := inputWidth p ss
    let save : Block (BinaryPanel.Port (s+1) k) (Fin s × Fin p) :=
      .wire (fun i => (i.1.castSucc,Fin.castLE (output_le p ss) i.2))
    let rest : Block (BinaryPanel.Port (s+1) k) (DigitPort p ss) :=
      .seq (.wire (fun i => (Fin.last s,i))) (decode p ss)
    .seq (PermissionBlockCircuit.block s k) ((Block.fork save rest).project splitPort)

theorem decode_correct (p : ℕ) (ss : List ℕ) (x : ℕ) (a : DigitPort p ss) :
    (decode p ss).run (enc (inputWidth p ss) x) a =
      enc p ((x.testBit a.1.val).toNat : ℤ) a.2 := by
  induction ss generalizing x with
  | nil => exact a.1.elim0
  | cons s ss ih =>
    rcases a with ⟨j,i⟩
    by_cases hj : j.val<s
    · let t : Fin s := ⟨j.val,hj⟩
      change Sum.elim _ _ (splitPort (p:=p) (ss:=ss) (s:=s) (j,i))=_
      rw [splitPort, dif_pos hj]
      change (PermissionBlockCircuit.block s (inputWidth p ss)).run (enc (_+_) (x:ℤ))
        (t.castSucc, Fin.castLE (output_le p ss) i) = _
      rw [PermissionBlockCircuit.run,PermissionBlockCircuit.channel_bit]
      simpa only [target,zero_add,one_mul,pow_zero,Fin.val_mk] using
        extract (p:=inputWidth p ss) (a:=0) (by simpa using output_le p ss)
          (((x.testBit j.val).toNat : ℕ) : ℤ) i
    · have feed : (fun i : Fin (inputWidth p ss) =>
          (PermissionBlockCircuit.block s (inputWidth p ss)).run (enc (_+_) (x:ℤ)) (Fin.last s,i)) =
          enc (inputWidth p ss) ((x/2^s:ℕ):ℤ) := by
        funext i
        simpa only [PermissionBlockCircuit.channel_quotient,target] using
          PermissionBlockCircuit.run s (inputWidth p ss) x (Fin.last s) i
      change Sum.elim _ _ (splitPort (p:=p) (ss:=ss) (s:=s) (j,i))=_
      rw [splitPort, dif_neg hj]
      change (decode p ss).run (fun i => (PermissionBlockCircuit.block s (inputWidth p ss)).run
        (enc (inputWidth p ss+cap s) (x:ℤ)) (Fin.last s,i)) (_,i)=_
      rw [feed,ih,Nat.testBit_div_two_pow]
      simp only [Nat.sub_add_cancel (Nat.le_of_not_gt hj)]

def decoderFee (q : ℕ) (ss : List ℕ) := (ss.map (fun s => PermissionBlockCircuit.price s q)).sum

theorem decode_cost (p q : ℕ) (ss : List ℕ) (room : inputWidth p ss≤q) :
    (decode p ss).gates ≤ decoderFee q ss := by
  induction ss with
  | nil => simp [decode, Block.gates,decoderFee]
  | cons s ss ih =>
    simp only [decode, Block.gates, Block.gates_project, Nat.zero_add]
    exact Nat.add_le_add (PermissionBlockCircuit.cost _ _ _ room)
      (ih ((Nat.le_add_right ..).trans room))

end Paper7.AtomicProcessing
