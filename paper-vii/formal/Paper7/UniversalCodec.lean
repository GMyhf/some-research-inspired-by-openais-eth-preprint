import Paper7.BooleanPrefix
import Mathlib.Data.Nat.Log

/-! A concrete binary description of NAND gates. Invalid predecessor
indices are excluded at the stage where a gate is executed. -/

namespace Paper7.UniversalCodec

open SharedCircuit

abbrev Code (s n : ℕ) := Bool ⊕ (Fin s ⊕ (Fin n×Fin n))

def number {s n : ℕ} : Code s n → ℕ
  | .inl b => if b then 1 else 0
  | .inr (.inl i) => 2+i.val
  | .inr (.inr (i,j)) => 2+s+i.val*s+j.val

def gate {s n : ℕ} : Code s n → BoolGate (Fin s) n
  | .inl b => .constant b
  | .inr (.inl i) => .input i
  | .inr (.inr (i,j)) => .nand i j

def ofGate {s n : ℕ} : BoolGate (Fin s) n → Code s n
  | .constant b => .inl b
  | .input i => .inr (.inl i)
  | .nand i j => .inr (.inr (i,j))

theorem gate_inverse {s n : ℕ} (g : BoolGate (Fin s) n) : gate (ofGate g)=g := by
  cases g <;> rfl

theorem number_bound {s n : ℕ} (hn : n≤s) (g : Code s n) : number g<2+s+s^2 := by
  rcases g with b | (i | ⟨i,j⟩)
  · cases b <;> dsimp [number] <;> omega
  · simp only [number]
    have hi := i.isLt
    omega
  · simp only [number]
    have hi : i.val+1≤s := by have hh := i.isLt; omega
    have hj : j.val<s := lt_of_lt_of_le j.isLt hn
    have hm := Nat.mul_le_mul_right s hi
    rw [Nat.add_mul,Nat.one_mul] at hm
    rw [pow_two]
    omega

theorem pair_injective {s n : ℕ} (hn : n≤s) (i j a b : Fin n)
    (h : i.val*s+j.val=a.val*s+b.val) : i=a ∧ j=b := by
  have hj : j.val<s := lt_of_lt_of_le j.isLt hn
  have hb : b.val<s := lt_of_lt_of_le b.isLt hn
  have hs : 0<s := by omega
  have hd := congrArg (fun z => z/s) h
  have hm := congrArg (fun z => z%s) h
  dsimp only at hd hm
  rw [Nat.add_comm (i.val*s) j.val,Nat.add_comm (a.val*s) b.val,
    Nat.add_mul_div_right _ _ hs,Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hb,Nat.zero_add,Nat.zero_add] at hd
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hb] at hm
  exact ⟨Fin.ext hd,Fin.ext hm⟩

theorem number_injective {s n : ℕ} (hn : n≤s) : Function.Injective (number (s:=s) (n:=n)) := by
  intro g h he
  rcases g with b | (i | ⟨i,j⟩) <;> rcases h with c | (a | ⟨a,d⟩)
  · cases b <;> cases c <;> simp_all [number]
  · cases b <;> simp [number] at he <;> omega
  · cases b <;> simp [number] at he <;> omega
  · cases c <;> dsimp [number] at he <;> omega
  · simp only [number] at he
    have hh : i=a := Fin.ext (by omega)
    simp [hh]
  · simp only [number] at he
    have hh := i.isLt
    omega
  · cases c <;> dsimp [number] at he <;> omega
  · simp only [number] at he
    have hh := a.isLt
    omega
  · simp only [number] at he
    obtain ⟨rfl,rfl⟩ := pair_injective hn i j a d (by omega)
    rfl

def width (s : ℕ) : ℕ := Nat.clog 2 (2+s+s^2)

def bits {s n : ℕ} (g : Code s n) : Fin (width s) → Bool :=
  FiniteThreshold.digits (width s) (number g)

theorem bits_number {s n : ℕ} (hn : n≤s) (g : Code s n) :
    FiniteThreshold.number (bits g)=number g :=
  FiniteThreshold.number_digits _ _ ((number_bound hn g).trans_le (Nat.le_pow_clog (by decide) _))

theorem bits_injective {s n : ℕ} (hn : n≤s) : Function.Injective (bits (s:=s) (n:=n)) := by
  intro g h he
  apply number_injective hn
  simpa only [bits_number hn] using congrArg FiniteThreshold.number he

theorem cardinality (s n : ℕ) : Fintype.card (Code s n)=2+s+n^2 := by
  simp [Code,pow_two,Nat.add_assoc]

theorem description_size (s : ℕ) :
    Fintype.card (Fin (s+1)×Fin (width s))=(s+1)*Nat.clog 2 (2+s+s^2) := by
  simp [width]

#print axioms number_bound
#print axioms bits_injective
#print axioms description_size

end Paper7.UniversalCodec
