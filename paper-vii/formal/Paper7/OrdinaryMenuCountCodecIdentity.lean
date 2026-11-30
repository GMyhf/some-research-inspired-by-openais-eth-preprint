import Paper7.OrdinaryMenuCountFields

/-! Equality of the emitted count bytes at every width, including the
empty word. A single ordinary head machine also serializes the answer
as a canonical natural number on every input whose value fits. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountFields.Codec
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation

/-- The original `WordClass.Advice.digits` written as a word. -/
def reference (w n:ℕ) := List.ofFn (fun i:Fin w=>n.testBit i.val)

theorem digits_word (w n:ℕ) : List.ofFn (CountFields.digits w n)=reference w n := rfl

theorem encoded (w n:ℕ) : NativeBinary.encode w (n:FinitePrecision.Word w)=reference w n :=
  (NativeBinary.encode_cast w n).trans (NativeBinary.low_digits w n)

theorem zero_width (n:ℕ) : reference 0 n=[] := rfl

theorem zero_value (w:ℕ) : reference w 0=List.replicate w false := by
  simp only [reference,Nat.zero_testBit,List.ofFn_const]

theorem padded (w n:ℕ) (fit:n<2^w) : reference (w+1) n=reference w n++[false] := by
  unfold reference
  rw [List.ofFn_succ',List.concat_eq_append]
  change _++[n.testBit w]=_
  rw [Nat.testBit_lt_two_pow fit]
  rfl

/-- A uniform ordinary printer on all fitting pairs. Padding with one
most significant zero also gives the canonical field of zero at width zero. -/
theorem all_widths {X:Type} (w n:X→ℕ) (fit:∀x,n x<2^w x) :
    Prints (fun x=>reference (w x) (n x)) (fun x=>Fields.natField (n x)) := by
  let s:=fun x=>reference (w x) (n x)
  have pad:Prints s (fun x=>reference (w x+1) (n x)):=
    ((copy s).append (constant s [false])).congr (fun x=>(padded (w x) (n x) (fit x)).symm)
  exact pad.then_ (CountFields.canonical (fun x=>w x+1) n (fun _=>Nat.succ_pos _)
    (fun x=>(fit x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))

#print axioms digits_word
#print axioms encoded
#print axioms zero_width
#print axioms zero_value
#print axioms all_widths
end Paper7.OrdinaryMenuPublic.CountFields.Codec
