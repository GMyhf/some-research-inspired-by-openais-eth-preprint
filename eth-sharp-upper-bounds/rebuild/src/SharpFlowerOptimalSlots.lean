import SharpFlowerOptimalRelabel
import SharpFlowerRawNonempty

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

/-- Actual bit-table slot numbering: even positive, odd negative. -/
def actualLit {n : ℕ} (z : Fin (2*n)) : Lit (Fin n) :=
  (⟨z.val/2,by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    simpa [Nat.mul_comm] using z.isLt⟩, decide (z.val%2=0))

@[simp] theorem actualLit_even {n : ℕ} (i : Fin n) : actualLit (evenLit i) = (i,true) := by
  apply Prod.ext
  · apply Fin.ext
    change (i.val+i.val)/2=i.val
    omega
  · change decide ((i.val+i.val)%2=0)=true
    exact decide_eq_true (by omega)

@[simp] theorem actualLit_odd {n : ℕ} (i : Fin n) : actualLit (oddLit i) = (i,false) := by
  apply Prod.ext
  · apply Fin.ext
    change (i.val+i.val+1)/2=i.val
    omega
  · change decide ((i.val+i.val+1)%2=0)=false
    exact decide_eq_false (by omega)

def actualSlot {n : ℕ} (l : Lit (Fin n)) : Fin (2*n) :=
  if l.2 then evenLit l.1 else oddLit l.1

def actualLitEquiv (n : ℕ) : Fin (2*n) ≃ Lit (Fin n) where
  toFun := actualLit
  invFun := actualSlot
  left_inv := by
    intro z
    change (if decide (z.val%2=0) then evenLit (actualLit z).1 else oddLit (actualLit z).1)=z
    by_cases h : z.val%2=0 <;> simp only [h,decide_true,decide_false,if_true] <;>
      apply Fin.ext <;> simp [evenLit,oddLit,actualLit] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [actualSlot]

theorem actualSlot_flip {n : ℕ} (l : Lit (Fin n)) :
    actualSlot (flip l)=if l.2 then oddLit l.1 else evenLit l.1 := by
  rcases l with ⟨i,b⟩
  cases b <;> rfl

#print axioms actualLitEquiv
#print axioms actualSlot_flip
end ETHSharpOuter.SparseDfs.Flower

