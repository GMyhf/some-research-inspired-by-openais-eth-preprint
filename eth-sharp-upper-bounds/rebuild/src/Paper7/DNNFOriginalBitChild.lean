import Paper7.DNNFOriginalBitOutput
import Paper7.DNNFOriginalBitPreparationAll

/-! Row calculation for each potential nice-decomposition edge. Both
parent and child names are variable binary inputs, including a presence
bit for each of the w slots. The computed row is precisely the one used
by the five-position gate construction. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream

inductive Kind where | leaf | pass | forget | join
  deriving DecidableEq

inductive NicePin (a N w : ℕ) where
  | used (i : Fin N) (slot : Fin w)
  | key (i : Fin N) (slot : Fin w) (j : Fin a)
  | kind (i : Fin N) (t : Kind)
  | label (i : Fin N) (j : Fin a)
  | child (i : Fin N) (side : Bool) (j : Fin (addressWidth N))
  | allowed (i : Fin N) (k : Fin (2^w))
  | root (j : Fin (addressWidth N))

def kindOf : BagStep V I → Kind
 | .leaf => .leaf | .pass _ => .pass | .forget .. => .forget | .join .. => .join

def stepChild {N : ℕ} {i : Fin N} : BagStep V (Fin i.val) → Bool → Option (Fin N)
  | .leaf,_ => none | .pass j,_ | .forget _ j,_ => some (down i j)
  | .join j k,b => some (down i (pair j k b))

def nicePins {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) : NicePin (addressWidth m) N w → Bool
  | .used i j => decide (j.val<(T.bag i).card)
  | .key i j h => if fit : j.val<(T.bag i).card then (e (T.enumerate i ⟨j.val,fit⟩).val).val.testBit h.val else false
  | .kind i t => decide (kindOf (T.step i)=t)
  | .label i j => match T.step i with | .forget x _ => (e x).val.testBit j.val | _ => false
  | .child i b j => match stepChild (i := i) (T.step i) b with | none => false | some t => addressBits t j
  | .allowed i k => decide (T.decode hw i k∈T.rows i)
  | .root j => addressBits T.root j

theorem decode_digit {V : Type} {N w : ℕ} (T : Nice V N) (hw : ∀ i,(T.bag i).card≤w)
    (i : Fin N) (k : Fin (2^w)) (j : Fin (T.bag i).card) :
    T.decode hw i k (T.enumerate i j) = k.val.testBit j.val := by
  unfold Nice.decode Nice.rowBits
  simp only [Equiv.coe_fn_symm_mk,Equiv.symm_apply_apply]
  let L := (T.bag i).card
  apply Bool.eq_iff_iff.mpr
  simp only [finTwoEquiv,Equiv.coe_fn_mk,beq_iff_eq,Fin.ext_iff]
  change (k.val % 2^L) / 2^j.val % 2 = 1 ↔ _
  rw [←decide_eq_true_eq (p := ((k.val % 2^L)/2^j.val%2=1)),←Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_mod_two_pow]
  simp [L,j.isLt]

theorem encode_digit {V : Type} {N w : ℕ} (T : Nice V N) (hw : ∀ i,(T.bag i).card≤w)
    (i : Fin N) (x : T.Row i) (h : Fin w) :
    (T.rowCode hw i x).val.testBit h.val =
      if fit : h.val<(T.bag i).card then x (T.enumerate i ⟨h.val,fit⟩) else false := by
  split
  next fit => rw [←decode_digit T hw i (T.rowCode hw i x) ⟨h.val,fit⟩,Nice.decode_code]
  next over =>
    have small : (T.rowCode hw i x).val < 2^(T.bag i).card := (finFunctionFinEquiv (T.rowBits i x)).isLt
    apply Nat.testBit_lt_two_pow
    exact small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt over))

def opposite {a N w : ℕ} (i t : Fin N) (k : Fin (2^w)) (h j : Fin w) (b : Bool) :
    Block (NicePin a N w) Unit :=
  if k.val.testBit j.val = b then .constant false else
    Block.combine (· && ·) (.input (.used i j)) (Block.equal a (.key i j) (.key t h))

def childDigit {a N w : ℕ} (i t : Fin N) (k : Fin (2^w)) (h : Fin w) (b : Bool) :
    Block (NicePin a N w) Unit :=
  Block.combine (fun used matched => used && (b ^^ matched)) (.input (.used t h))
    (anyG (fun j => opposite i t k h j b) (List.finRange w))

theorem anyG_bound {I α : Type} (f : α→Block I Unit) (js : List α) (P : ℕ)
    (one : ∀ j,(f j).gates≤P) : (anyG f js).gates ≤ js.length*(P+1)+1 := by
  induction js with
  | nil => simp [anyG,Block.gates]
  | cons j js ih =>
    have h := one j
    simp only [anyG,Block.gates_combine,List.length_cons,Nat.succ_mul]
    omega

theorem childDigit_cost {a N w : ℕ} (i t : Fin N) (k : Fin (2^w)) (h : Fin w) (b : Bool) :
    (childDigit (a := a) i t k h b).gates ≤ w*(2*a+3)+2 := by
  have H := anyG_bound (fun j => opposite (a := a) i t k h j b) (List.finRange w) (2*a+2) (by
    intro j
    by_cases same : k.val.testBit j.val = b <;> simp [opposite,same,Block.gates])
  simp only [List.length_finRange] at H
  simp [childDigit]
  omega

theorem opposite_value {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) (i t : Fin N) (k : Fin (2^w)) (h j : Fin w) (b : Bool)
    (hh : h.val<(T.bag t).card) :
    (opposite i t k h j b).run (nicePins e T hw) () = true ↔
      ∃ hj : j.val<(T.bag i).card,k.val.testBit j.val ≠ b ∧
        (T.enumerate i ⟨j.val,hj⟩).val = (T.enumerate t ⟨h.val,hh⟩).val := by
  by_cases bits : k.val.testBit j.val = b
  · simp [opposite,bits,Block.run]
  by_cases hj : j.val<(T.bag i).card
  · simp [opposite,bits,nicePins,hj,hh]
    constructor
    · intro eq
      exact e.injective (addressBits_inj m (funext eq))
    · intro eq j
      rw [eq]
  · simp [opposite,bits,nicePins,hj]

theorem childDigit_value {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) (i t : Fin N) (k : Fin (2^w)) (h : Fin w) (b : Bool) :
    (childDigit i t k h b).run (nicePins e T hw) () =
      (T.rowCode hw t (T.childRow i t (T.decode hw i k) b)).val.testBit h.val := by
  rw [encode_digit]
  by_cases hh : h.val<(T.bag t).card
  · let x := T.enumerate t ⟨h.val,hh⟩
    let hit := (anyG (fun j => opposite i t k h j b) (List.finRange w)).run (nicePins e T hw) ()
    have H : hit = true ↔ ∃ hj : x.val∈T.bag i,T.decode hw i k ⟨x.val,hj⟩ ≠ b := by
      simp only [hit,anyG_run,List.any_eq_true,List.mem_finRange,true_and,opposite_value e T hw i t k h _ b hh]
      constructor
      · rintro ⟨j,hj,ne,eq⟩
        have M : x.val∈T.bag i := eq ▸ (T.enumerate i ⟨j.val,hj⟩).property
        have E : (⟨x.val,M⟩ : T.bag i) = T.enumerate i ⟨j.val,hj⟩ := Subtype.ext eq.symm
        exact ⟨M,by rw [E,decode_digit]; exact ne⟩
      · rintro ⟨memb,ne⟩
        let z := (T.enumerate i).symm ⟨x.val,memb⟩
        let j : Fin w := ⟨z.val,z.isLt.trans_le (hw i)⟩
        have eq : T.enumerate i z = ⟨x.val,memb⟩ := (T.enumerate i).apply_symm_apply _
        exact ⟨j,z.isLt,by rw [←decode_digit T hw i k z,eq]; exact ne, congrArg Subtype.val eq⟩
    change (decide (h.val<(T.bag t).card) && (b ^^ hit)) = _
    rw [dif_pos hh,decide_eq_true hh,Bool.true_and]
    change (b ^^ hit) = (if m : x.val∈T.bag i then T.decode hw i k ⟨x.val,m⟩ else b)
    by_cases mem : x.val∈T.bag i
    · rw [dif_pos mem]
      simp only [mem,exists_prop_of_true] at H
      cases b <;> cases hx : T.decode hw i k ⟨x.val,mem⟩ <;> cases hy : hit <;> simp_all
    · simp [mem] at H ⊢
      simp [H]
  · simp [childDigit,nicePins,hh]

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.childDigit_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.childDigit_cost
