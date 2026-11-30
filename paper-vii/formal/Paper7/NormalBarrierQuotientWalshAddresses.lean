import Paper7.NormalBarrierQuotientWalshCompareWord

/-! Every marked coefficient has an explicit physical address. Its
little-endian data are the test bits of its modular representative. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming FinitePrecision

theorem tag_len (s : Bool) (xs : List Bool) : (Interleave.tag s xs).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [Interleave.tag,List.length_cons,ih]

theorem tag_at (s : Bool) (xs : List Bool) (i : Fin xs.length) :
    (Interleave.tag s xs)[i.val]'(by rw [tag_len];exact i.isLt) = some (s && decide (i.val=0),xs.get i) := by
  induction xs generalizing s with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Interleave.tag]
    · simpa only [Interleave.tag,List.getElem_cons_succ,Fin.val_succ,decide_eq_false (Nat.succ_ne_zero _),
        Bool.and_false,Bool.false_and] using ih false j

def bit (w : ℕ) (z : ℤ) (i : Fin w) := (z : Word w).val.testBit i.val
def row (k : ℕ) (z r : ℤ) : Row :=
  ⟨(bit (k+1) z 0,bit (k+1) r 0),List.ofFn (fun i : Fin k => (bit (k+1) z i.succ,bit (k+1) r i.succ))⟩
theorem row_bits (k : ℕ) (z r : ℤ) : (row k z r).bits=List.ofFn (fun i : Fin (k+1) => (bit (k+1) z i,bit (k+1) r i)) :=
  (List.ofFn_succ (f := fun i : Fin (k+1) => (bit (k+1) z i,bit (k+1) r i))).symm
theorem row_len (k : ℕ) (z r : ℤ) : (row k z r).bits.length=k+1 := by rw [row_bits,List.length_ofFn]

theorem entry_len (w : ℕ) (z : ℤ) : (IntegerFile.entry_ w z).length=w := by
  rw [IntegerFile.entry_,tag_len,NativeBinary.encode,NativeBinary.low_digits,List.length_ofFn]
theorem pack_len (w : ℕ) (zs : List ℤ) : (IntegerFile.pack w zs).length=zs.length*w := by
  induction zs with
  | nil => simp [IntegerFile.pack]
  | cons a zs ih =>
    simp only [IntegerFile.pack,List.flatMap_cons,List.length_append,entry_len,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

private theorem front {α : Type} (d : α) (l r : List α) (j : ℕ) (in_ : j<l.length) :
    sym d (l++r) j=l[j] := by
  simp only [sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg j)),Int.toNat_natCast,List.getElem?_append_left in_,
    List.getElem?_eq_getElem in_,Option.getD_some]
private theorem past {α : Type} (d : α) (l r : List α) (j : ℕ) :
    sym d (l++r) (l.length+j:ℕ)=sym d r j := by
  simp only [sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),Int.toNat_natCast]
  rw [List.getElem?_append_right (by omega : l.length≤l.length+j),Nat.add_sub_cancel_left]

theorem entry_at (w : ℕ) (z : ℤ) (i : Fin w) :
    (IntegerFile.entry_ w z)[i.val]'(by rw [entry_len]; exact i.isLt) = some (decide (i.val=0),bit w z i) := by
  let bs := List.ofFn (bit w z)
  have h : bs.length=w := List.length_ofFn
  have eq_ : NativeBinary.encode w (z:Word w)=bs := NativeBinary.low_digits ..
  have which := tag_at true bs ⟨i.val,h.symm ▸ i.isLt⟩
  simp only [bs,List.get_ofFn,Bool.true_and] at which
  unfold IntegerFile.entry_
  simpa only [eq_,bs] using which

theorem packed_at (w : ℕ) (zs : List ℤ) (j : Fin zs.length) (i : Fin w) :
    sym none (IntegerFile.pack w zs) (j.val*w+i.val:ℕ) = some (decide (i.val=0),bit w (zs.get j) i) := by
  induction zs with
  | nil => exact j.elim0
  | cons z zs ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.get_cons_zero]
      change sym none (IntegerFile.entry_ w z++IntegerFile.pack w zs) i.val=_
      rw [front _ _ _ _ (by rw [entry_len]; exact i.isLt)];exact entry_at w z i
    · change sym none (IntegerFile.entry_ w z++IntegerFile.pack w zs) ((j.val+1)*w+i.val:ℕ) = _
      rw [show (j.val+1)*w+i.val=(IntegerFile.entry_ w z).length+(j.val*w+i.val) by rw [entry_len,Nat.succ_mul];omega,past]
      exact ih j

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.packed_at
