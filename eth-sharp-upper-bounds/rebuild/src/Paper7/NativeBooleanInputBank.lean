import Paper7.NativeBooleanOriginalInputs

/-! The absolute input bank is the original input in its original order:
eighteen public zero slots, then eighteen identical word slots per bit. -/
namespace Paper7.NativeBoolean

def bankWord {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (j : ℕ) : R:=
  if j<18 then 0 else if h:j/18-1<n then bit (x ⟨j/18-1,h⟩) else 0

theorem bank_zero {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (j : ℕ) (hj : j<18) :
    bankWord (R:=R) n x j=0:=by simp [bankWord,hj]

theorem bank_literal {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (i : Fin n) (r : ℕ) (hr : r<18) :
    bankWord (R:=R) n x (18*(i.val+1)+r)=bit (x i) := by
  have notzero : ¬18*(i.val+1)+r<18:=by omega
  have quotient : (18*(i.val+1)+r)/18-1=i.val:=by omega
  simp only [bankWord,if_neg notzero,quotient,dif_pos i.isLt]

theorem bank_reverse {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (j : ℕ) (hj : j<18*(n+1)) :
    initial (R:=R) (inputPorts n) x (18*(n+1)-1-j)=bankWord n x j := by
  let k:=(18*(n+1)-1-j)/18
  by_cases low : j<18
  · have index : k=n:=by dsimp [k];omega
    have missing : (inputPorts n)[k]?=none:=List.getElem?_eq_none (by rw [input_ports_length,index])
    unfold initial
    rw [missing,bank_zero n x j low]
  · have ki : k<n:=by dsimp [k];omega
    have inside : k<(inputPorts n).length:=by rw [input_ports_length];exact ki
    have input_i : j/18-1<n:=by omega
    have index : (⟨k,ki⟩:Fin n).rev=⟨j/18-1,input_i⟩:=by
      apply Fin.ext
      simp only [Fin.val_rev]
      dsimp [k]
      omega
    unfold initial
    rw [List.getElem?_eq_getElem inside]
    simp only [inputPorts,List.getElem_ofFn]
    rw [index]
    simp only [bankWord,if_neg low,dif_pos input_i]

#print axioms bank_reverse
end Paper7.NativeBoolean
