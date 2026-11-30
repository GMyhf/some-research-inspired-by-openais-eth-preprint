import Paper7.DenseOriginalGridRate
import Paper7.CircuitBlocksLocalVerdict

/-! The two reserved colors occupy words zero and one. Every ordinary
color i occupies the binary word i+2 in least-significant-bit order. -/
namespace Paper7.DenseGridPrice
open CircuitBlocks.Boundary.BlockEntry

def specialOrder : Bool ≃ Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=decide (i.val=1)
  left_inv b:=by cases b <;>rfl
  right_inv i:=by fin_cases i <;>rfl

theorem alphabet_size (w : ℕ) (h : 1≤w) : 2+ordinaryColors w=2^w := by
  have two : 2≤(2:ℕ)^w:=(show 2=(2:ℕ)^1 by decide) ▸ Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
  unfold ordinaryColors;omega

def colorNumber (w : ℕ) (h : 1≤w) : (Bool⊕Fin (ordinaryColors w))≃Fin (2^w) :=
  (specialOrder.sumCongr (Equiv.refl _)).trans ((finSumFinEquiv).trans (finCongr (alphabet_size w h)))

def bits (w : ℕ) (h : 1≤w) : (Bool⊕Fin (ordinaryColors w))≃(Fin w→Bool) :=
  (colorNumber w h).trans (digitOrder w)

theorem reserved (w : ℕ) (h : 1≤w) (i : Fin w) :
    bits w h (.inl false) i=(0:ℕ).testBit i.val ∧ bits w h (.inl true) i=(1:ℕ).testBit i.val := ⟨rfl,rfl⟩
theorem ordinary_word (w : ℕ) (h : 1≤w) (j:Fin (ordinaryColors w)) (i:Fin w) :
    bits w h (.inr j) i=(2+j.val).testBit i.val := rfl

end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.ordinary_word
