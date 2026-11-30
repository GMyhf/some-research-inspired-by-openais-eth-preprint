import SharpFlowerTotalStream
import SharpFlowerScanBudget

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

theorem ReverseBitmap.acc_len_le {k : ℕ} (x : ReverseBitmap k) (j : ℕ) :
    (x.acc j).length≤j := by
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    by_cases h:j<x.bitmap.length
    · cases e:x.bitmap[j] <;> simp [acc,h,e] <;> omega
    · simp only [acc,dif_neg h]
      omega

theorem NormInput.acc_len_le (x : NormInput) (j : ℕ) : (x.acc j).length≤j := by
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    by_cases h:j<x.rows.length
    · by_cases q:(x.query j h).hit x.rows.length=true <;> simp [acc,h,q] <;> omega
    · simp only [acc,dif_neg h]
      omega

theorem AnyCompact.normal_len_le (x : AnyCompact) : x.normal.length ≤ x.raw.length := by
  by_cases h:x.raw=[]
  · simp [normal,h]
  · simpa only [normal,dif_neg h,atoms] using (x.atoms h).acc_len_le x.raw.length

theorem ReverseBitmap.normal_len_le {k : ℕ} (x : ReverseBitmap k) :
    x.rawRows.normal.length≤(x.slots+1)^k :=
  (x.rawRows.normal_len_le.trans (x.acc_len_le x.bitmap.length)).trans_eq x.exact

private theorem flatMap_len_bound {A B : Type} (g : A→List B) (s : List A) (c : ℕ)
    (all_ : ∀ a∈s,(g a).length≤c) : (s.flatMap g).length≤s.length*c := by
  induction s with
  | nil => simp
  | cons r s ih =>
    obtain h := ih (fun t ht=>all_ t (by simp [ht]))
    have p := all_ r (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem UnitsRequest.units_len (x : UnitsRequest) : x.units.length≤2*x.vars := by
  have h : x.units.length≤(List.finRange x.vars).length*2 := by
    apply flatMap_len_bound
    intro i _
    by_cases p:evenLit i∈x.H <;> by_cases q:oddLit i∈x.H <;> simp [p,q]
  simpa [Nat.mul_comm] using h

theorem RawScan.child_len (x : RawScan) (b : Bool) :
    (x.acc b x.rows.length).length≤x.rows.length+(if b then x.units.length else 1) := by
  let f : Finset (Fin x.n) → List (Finset (Fin x.n)) := fun C=>RawChildRow (x.row C) b
  have bb := flatMap_len_bound f x.rows.reverse 1 (fun C _=>by
    unfold f
    by_cases q:(x.row C).hit <;> cases b <;> simp [RawChildRow,q])
  have a : (x.rows.reverse.flatMap f).length≤x.rows.length := by
    simpa only [List.length_reverse,Nat.mul_one] using bb
  change ((x.rows.take x.rows.length).reverse.flatMap f ++
    (if b then x.units else [x.H])).length≤_
  rw [List.take_length,List.length_append]
  cases b
  · change (x.rows.reverse.flatMap f).length+1≤x.rows.length+1
    omega
  · change (x.rows.reverse.flatMap f).length+x.units.length≤x.rows.length+x.units.length
    omega
#print axioms ReverseBitmap.normal_len_le
#print axioms UnitsRequest.units_len
#print axioms RawScan.child_len
end ETHSharpOuter.SparseDfs.Flower




