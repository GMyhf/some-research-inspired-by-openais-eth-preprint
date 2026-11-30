import Paper7.BackdoorPhysicalTrits

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits
def digit (ds:List (Fin 3)) (i:ℕ):Fin 3:=ds[i]?.getD 0
def carries (ds:List (Fin 3)) (i:ℕ):Bool:=(ds.take i).all (fun x=>decide (x=2))
theorem digit_zero (d:Fin 3) (ds:List (Fin 3)):digit (d::ds) 0=d:=rfl
theorem digit_succ (d:Fin 3) (ds:List (Fin 3)) (j:ℕ):digit (d::ds) (j+1)=digit ds j:=rfl
theorem digit_at (ds:List (Fin 3)) (j:ℕ) (h:j<ds.length):digit ds j=ds[j]:=by simp [digit,List.getElem?_eq_getElem h]

theorem carries_zero (ds:List (Fin 3)):carries ds 0=true:=rfl
theorem carries_cons (d:Fin 3) (ds:List (Fin 3)) (i:ℕ):carries (d::ds) (i+1)=(decide (d=2) && carries ds i):=rfl

theorem carries_iff (ds:List (Fin 3)) (i:ℕ) (len:i≤ds.length):carries ds i=true ↔ ∀j < i,digit ds j=2:=by
  induction ds generalizing i with
  | nil=>
    have z:i=0:=by simpa using len
    subst i;simp [carries]
  | cons d ds ih=>cases i with
    | zero=>simp [carries]
    | succ i=>
      rw [carries_cons,Bool.and_eq_true,decide_eq_true_eq,ih i (by simpa using len)]
      constructor
      · rintro ⟨yes,all_⟩ j bound;cases j with
        | zero=>exact yes
        | succ j=>exact all_ j (Nat.lt_of_succ_lt_succ bound)
      · intro all_;exact ⟨all_ 0 (by omega),fun j hi=>all_ (j+1) (by omega)⟩

theorem final_carry (ds:List (Fin 3)):(advance ds).1=carries ds ds.length:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    rw [List.length_cons,carries_cons];by_cases end_:d=2 <;>simp [advance,end_,ih]

theorem advance_digit (ds:List (Fin 3)) (j:ℕ) (h:j<ds.length):
    digit (advance ds).2 j=(if carries ds j then digit ds j+1 else digit ds j):=by
  induction ds generalizing j with
  | nil=>simp at h
  | cons d ds ih=>
    cases j with
    | zero=>
      by_cases eq:d=2
      · subst d;simp only [advance,if_true,digit_zero,carries_zero,Fin.reduceAdd]
      · simp only [advance,if_neg eq,digit_zero,carries_zero,if_true]
    | succ j=>
      have hj:j<ds.length:=by simpa using h
      by_cases eq:d=2
      · subst d;simpa only [advance,if_true,digit_succ,carries_cons,decide_true,Bool.true_and] using ih j hj
      · simp only [advance,if_neg eq,digit_succ,carries_cons,decide_eq_false eq,Bool.false_and,Bool.false_eq_true,if_false]

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits.advance_digit
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits.carries_iff
