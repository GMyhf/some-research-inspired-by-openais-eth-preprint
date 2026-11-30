import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Paper7.PolynomialBounds

def Bounded (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n,f n≤C*(n+1)^d

theorem const (c : ℕ) : Bounded (fun _ => c) := ⟨c,0,by simp⟩

theorem identity : Bounded id := ⟨1,1,by intro n; simp⟩

theorem mono {f g : ℕ → ℕ} (h : ∀ n,f n≤g n) (hg : Bounded g) : Bounded f := by
  obtain ⟨C,d,hd⟩ := hg
  exact ⟨C,d,fun n => (h n).trans (hd n)⟩

theorem add {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun n => f n+g n) := by
  obtain ⟨C,d,hd⟩ := hf
  obtain ⟨A,e,he⟩ := hg
  refine ⟨C+A,d+e,fun n => ?_⟩
  have hd' : (n+1)^d≤(n+1)^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  have he' : (n+1)^e≤(n+1)^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _≤C*(n+1)^(d+e)+A*(n+1)^(d+e) :=
      Nat.add_le_add ((hd n).trans (Nat.mul_le_mul_left C hd')) ((he n).trans (Nat.mul_le_mul_left A he'))
    _=_ := by ring

theorem mul {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun n => f n*g n) := by
  obtain ⟨C,d,hd⟩ := hf
  obtain ⟨A,e,he⟩ := hg
  refine ⟨C*A,d+e,fun n => ?_⟩
  calc
    _≤(C*(n+1)^d)*(A*(n+1)^e) := Nat.mul_le_mul (hd n) (he n)
    _=_ := by rw [pow_add]; ring

theorem power {f : ℕ → ℕ} (hf : Bounded f) (k : ℕ) : Bounded (fun n => (f n)^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using mul ih hf

theorem comp {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun n => f (g n)) := by
  obtain ⟨C,d,hd⟩ := hf
  have hg' : Bounded (fun n => g n+1) := add hg (const 1)
  exact mono (fun n => hd (g n)) (mul (const C) (power hg' d))

#print axioms add
#print axioms mul
#print axioms comp

end Paper7.PolynomialBounds
