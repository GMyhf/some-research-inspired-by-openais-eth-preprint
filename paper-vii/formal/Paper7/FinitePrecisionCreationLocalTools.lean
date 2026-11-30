import Paper7.FinitePrecisionCreationTerminal
import Paper7.FinitePrecisionDepth

/-! Zero terminal price is exactly an ordinary finite-word program.
These conversion lemmas keep the original numeric input coordinates. -/

namespace Paper7.CreationPrice

open FinitePrecision MvPolynomial
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {side : I→ℕ}

theorem ordinary_iff_price_zero (w : ℕ) (f : Box side→ℤ) :
    WordGate side w (fun x=>(f x : Word w)) ↔ terminalPrice w f=0 := by
  have numeric : WordGate side w (fun x=>(f x : Word w)) ↔ Terminal w 0 f := by
    rw [terminal_iff_numerator]
    constructor
    · intro h
      obtain ⟨P,hP⟩:=wordGate_representation h
      refine ⟨P,fun x=>?_⟩
      have eq := congrFun hP x
      change (eval (fun i=>((x i).val : ℤ)) P : Word w)=(f x : Word w) at eq
      have congr := (ZMod.intCast_eq_intCast_iff _ _ (2^w)).mp eq
      simpa only [pow_zero,zero_add,one_mul,Nat.cast_pow,Nat.cast_ofNat] using congr
    · rintro ⟨P,hP⟩
      have eq : evaluateWord w P=(fun x=>(f x : Word w)) := by
        funext x
        apply (ZMod.intCast_eq_intCast_iff _ _ (2^w)).mpr
        simpa only [pow_zero,zero_add,one_mul,Nat.cast_pow,Nat.cast_ofNat] using hP x
      exact eq ▸ polynomial_wordGate w P
  rw [numeric,terminal_iff_price_le]
  omega

theorem ordinary_translate (w : ℕ) (f : Box side→ℤ) (P : MvPolynomial I ℤ) :
    WordGate side w (fun x=>((f x+eval (fun i=>((x i).val : ℤ)) P : ℤ) : Word w)) ↔
      WordGate side w (fun x=>(f x : Word w)) := by
  rw [ordinary_iff_price_zero,ordinary_iff_price_zero,price_translate]

theorem ordinary_scaled (N p : ℕ) (f : UnaryBox N→ℤ) (enough : factOrder (N-1)≤p) :
    WordGate (fun _ : Unit=>N) (p+1) (fun x=>(((2:ℤ)^p*f x : ℤ) : Word (p+1))) := by
  apply (ordinary_iff_price_zero _ _).mpr
  have bound:=scaled_price_le N p f
  omega

#print axioms ordinary_iff_price_zero
#print axioms ordinary_translate
#print axioms ordinary_scaled

end Paper7.CreationPrice
