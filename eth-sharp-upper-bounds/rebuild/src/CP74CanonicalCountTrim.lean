import CP74CountTrim
import CanonicalCountWord

namespace SharpETH.PortTrim.CP74
open SharpETH.Output
open Paper7.NativeDfsControl.Files

theorem trim_append (x y : List Bool) : trim (x ++ y) = trim (x ++ trim y) := by
  have fixed (z : List Bool) (b : Bool) (h : trim z = z) :
      trim (keep b z) = keep b z := by
    by_cases e : b=false ∧ z=[]
    · simp [keep,e,trim]
    · simp [keep,e,trim,h]
  have idem (w : List Bool) : trim (trim w) = trim w := by
    induction w with
    | nil => rfl
    | cons b w ih => exact fixed _ b ih
  induction x with
  | nil => simpa using (idem y).symm
  | cons b x ih => simp [trim,ih]

theorem trim_zeroes (k : Nat) : trim (List.replicate k false) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,trim,keep,ih]

theorem trim_last_true (x : List Bool) : trim (x++[true]) = x++[true] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [trim,keep,ih]

theorem normalized_canonicalize (w : List Bool) : normalized w = canonicalize w := by
  cases h : classify w.reverse with
  | none =>
    have u := congrArg List.reverse (classify_none _ h)
    simp only [List.reverse_reverse,List.reverse_replicate] at u
    have e : trim w = [] := by
      conv_lhs => rw [u]
      exact trim_zeroes w.reverse.length
    simp [normalized,h,canonicalize,e]
  | some kr =>
    obtain ⟨k,r⟩ := kr
    have u := congrArg List.reverse (classify_some _ _ _ h)
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,
      List.reverse_replicate] at u
    have e : trim w = r.reverse ++ [true] := by
      rw [u,trim_append (r.reverse++[true]) _,trim_zeroes,List.append_nil,trim_last_true]
    rw [canonicalize,e]
    simp [normalized,h]
    cases r.reverse <;> rfl

theorem canonical_count_printer :
    Prints (fun w : List Bool => w) (fun w => countWord (value w)) :=
  actual_count_trim.congr (fun w => (normalized_canonicalize w).trans (canonicalize_countWord w))

#print axioms trim_append
#print axioms normalized_canonicalize
#print axioms canonical_count_printer
end SharpETH.PortTrim.CP74
