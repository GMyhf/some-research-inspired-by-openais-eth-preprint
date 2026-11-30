import Paper7.CircuitOracleLength
import Paper7.FinitePrecisionExposedDigit

/-! Explicit finite addresses for a stage. The shared advice names
each potential canonical payload, including its entire binary code. -/

namespace Paper7.CircuitLanguages.Relativized.Stage
open Hidden
namespace Coding

def num (s : Word) := FiniteThreshold.number s.get

theorem num_lt (s : Word) : num s<2^s.length := FiniteThreshold.number_lt _

def key (n : ℕ) (s : Word) : Option (Fin (2^n)) :=
  if h : s.length=n then some ⟨num s,h ▸ num_lt s⟩ else none

def bits (n : ℕ) (i : Fin (2^n)) : Word := List.ofFn ((ExposedDigit.bitWord n).symm i)

theorem bits_length (i : Fin (2^n)) : (bits n i).length=n := List.length_ofFn

theorem input_key (x : Fin n→Bool) : key n (List.ofFn x)=some (ExposedDigit.bitWord n x) := by
  rw [key,dif_pos List.length_ofFn,Option.some.injEq]
  apply Fin.ext
  change FiniteThreshold.number (List.ofFn x).get=FiniteThreshold.number x
  have words : Fields.word (List.ofFn x)=⟨n,x⟩ := Fields.word_bits ⟨n,x⟩
  exact congrArg (fun v : ReductionLanguages.Input => FiniteThreshold.number v.2) words

theorem key_bits (i : Fin (2^n)) : key n (bits n i)=some i := by
  rw [bits,input_key,Equiv.apply_symm_apply]

def slot (z : Word) := 2^z.length+num z-1

theorem slot_next (z : Word) : slot z<2^(z.length+1)-1 := by
  rw [slot,pow_succ]
  have h := num_lt z
  have p := Nat.two_pow_pos z.length
  omega

theorem slot_lower (z : Word) : 2^z.length-1≤slot z := by unfold slot; omega

theorem slot_inj : Function.Injective slot := by
  intro a b same
  have len : a.length=b.length := by
    rcases lt_trichotomy a.length b.length with lt|eq|gt
    · have u := slot_next a
      have v := slot_lower b
      have h := Nat.pow_le_pow_right (by decide : 0<2) lt
      omega
    · exact eq
    · have u := slot_next b
      have v := slot_lower a
      have h := Nat.pow_le_pow_right (by decide : 0<2) gt
      omega
  have numbers : num a=num b := by
    unfold slot at same
    rw [len] at same
    have h := Nat.two_pow_pos b.length
    omega
  have typed {m n : ℕ} (x : Fin m→Bool) (y : Fin n→Bool) (h : m=n)
      (v : FiniteThreshold.number x=FiniteThreshold.number y) :
      (⟨m,x⟩ : ReductionLanguages.Input)=⟨n,y⟩ := by
    subst n
    exact congrArg (Sigma.mk m) (FiniteThreshold.number_injective m v)
  have result := congrArg Fields.bits (typed a.get b.get len numbers)
  simpa [Fields.bits] using result

def count (D : ℕ) := 2^(D+1)-1

def address (D : ℕ) (z : Word) (h : z.length≤D) : Fin (count D) :=
  ⟨slot z,(slot_next z).trans_le (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1)⟩

noncomputable def advice (D : ℕ) (f : Word→Bool) (i : Fin (count D)) : Bool := by
  classical exact if existsName : ∃z : Word, z.length≤D ∧ slot z=i.val then f existsName.choose else false

theorem advice_read (D : ℕ) (f : Word→Bool) (z : Word) (len : z.length≤D) :
    advice D f (address D z len)=f z := by
  classical
  unfold advice
  have existsName : ∃u : Word, u.length≤D ∧ slot u=(address D z len).val := ⟨z,len,rfl⟩
  rw [dif_pos existsName,slot_inj existsName.choose_spec.2]

end Coding

def cell (n w : ℕ) (s : Raw) : Option (Cell (2^n) (2^w)) := do
  let i ← Coding.key n s.1
  let a ← Coding.key w s.2
  return (i,a)

def install (base : Raw→Bool) (n w : ℕ) (u : World (2^n) (2^w)) (s : Raw) : Bool :=
  ((cell n w s).map (mark u)).getD (base s)

theorem at_target (base : Raw→Bool) (u : World (2^n) (2^w)) (i : Fin (2^n)) (a : Fin (2^w)) :
    install base n w u (Coding.bits n i,Coding.bits w a)=mark u (i,a) := by
  simp [install,cell,Coding.key_bits]

theorem below (base : Raw→Bool) (u : World (2^n) (2^w)) (s : Raw)
    (short : (raw s.1 s.2).length<2*n+2+w) : install base n w u s=base s := by
  rw [raw_size] at short
  by_cases x : s.1.length=n
  · have y : s.2.length≠w := by omega
    simp [install,cell,Coding.key,x,y]
  · simp [install,cell,Coding.key,x]

end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Coding.slot_inj
#print axioms Paper7.CircuitLanguages.Relativized.Stage.at_target
