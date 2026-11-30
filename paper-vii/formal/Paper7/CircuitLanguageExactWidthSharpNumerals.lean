import Paper7.CircuitLanguageExactWidthSharpCells

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized CircuitEncoding FiniteThreshold

def amount : Word→ℕ
  | []=>0 | b::xs=>(if b then 2^xs.length else 0)+amount xs

theorem digits_value (y : Fin w→Bool):amount (List.ofFn y)=FiniteThreshold.number y:=by
  induction w with
  | zero=>rfl
  | succ w ih=>
    rw [List.ofFn_succ,amount,List.length_ofFn,ih];rfl

theorem amount_field (w j : ℕ) (small:j<2^w):amount (Code.field w j)=j:=
  (digits_value (FiniteThreshold.digits w j)).trans (number_digits w j small)

theorem canonical_field (xs : Word):Code.field xs.length (amount xs)=xs:=by
  have same:List.ofFn xs.get=xs:=List.ofFn_get xs
  have value:amount xs=number xs.get:=(congrArg amount same).symm.trans (digits_value xs.get)
  have small:=number_lt xs.get
  have eq:FiniteThreshold.digits xs.length (amount xs)=xs.get:=number_injective _ (by rw [value,number_digits _ _ small])
  rw [Code.field,eq,same]

theorem append_amount (xs ys : Word):amount (xs++ys)=amount xs*2^ys.length+amount ys:=by
  induction xs with
  | nil=>simp [amount]
  | cons b xs ih=>cases b <;>simp only [List.cons_append,amount,Bool.false_eq_true,if_false,zero_add,
      if_true,List.length_append,pow_add,ih];ring

theorem zero_value (n : ℕ):amount (List.replicate n false)=0:=by
  induction n with | zero=>rfl | succ n ih=>simp [List.replicate_succ,amount,ih]
theorem ones_value (n : ℕ):amount (List.replicate n true)+1=2^n:=by
  induction n with | zero=>rfl | succ n ih=>simp only [List.replicate_succ,amount,if_true,List.length_replicate,Nat.pow_succ];omega

theorem zero_field (w : ℕ):Code.field w 0=List.replicate w false:=by
  simpa only [List.length_replicate,zero_value] using canonical_field (List.replicate w false)
theorem last_field (w : ℕ):Code.field w (2^w-1)=List.replicate w true:=by
  have h:=canonical_field (List.replicate w true)
  rw [List.length_replicate,show amount (List.replicate w true)=2^w-1 by have e:=ones_value w;omega] at h;exact h

theorem pivot (xs : Word):xs=List.replicate xs.length true ∨ ∃pre k,xs=pre++false::List.replicate k true:=by
  induction xs with
  | nil=>exact Or.inl rfl
  | cons a xs ih=>
    rcases ih with h|⟨p,k,h⟩
    · cases a with
      | false=>exact Or.inr ⟨[],xs.length,congrArg (false::·) h⟩
      | true=>exact Or.inl (by simpa only [List.length_cons,List.replicate_succ] using congrArg (true::·) h)
    · exact Or.inr ⟨a::p,k,congrArg (a::·) h⟩

theorem next_field (w j : ℕ) (small:j+1<2^w):
    ∃pre k,Code.field w j=pre++false::List.replicate k true ∧ Code.field w (j+1)=pre++true::List.replicate k false:=by
  let a:=Code.field w j;let val:=amount_field w j (by omega)
  have len:a.length=w:=Code.field_length ..
  rcases pivot a with full|⟨pre,k,given⟩
  · rw [len] at full
    have bad:=congrArg amount full
    have one:=ones_value w;change amount a=j at val;omega
  · refine ⟨pre,k,given,?_⟩
    let z:=pre++true::List.replicate k false
    have len':z.length=w:=by
      have h:=congrArg List.length given
      simp only [List.length_append,List.length_cons,List.length_replicate,len] at h;simpa only [z,List.length_append,List.length_cons,List.length_replicate] using h.symm
    have bumped:amount z=j+1:=by
      change amount a=j at val;rw [given,append_amount,amount] at val
      simp only [z,append_amount,amount,if_true,List.length_cons,List.length_replicate,zero_value,add_zero]
      simp only [Bool.false_eq_true,if_false,zero_add,List.length_cons,List.length_replicate] at val
      have one:=ones_value k;omega
    have result:=canonical_field z;rw [len',bumped] at result;exact result

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.next_field

