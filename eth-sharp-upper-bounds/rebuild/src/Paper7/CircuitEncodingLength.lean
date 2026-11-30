import Paper7.CircuitEncodingFile
import Paper7.CircuitEncodingCoordinates
import Mathlib.Tactic.Linarith

/-! A numeric inversion of the genuine fixed-address file length.
It also applies to longer encodings meeting the same lower charge.
The final universal bound has an explicit sublinear modulus. -/

namespace Paper7.CircuitEncoding.Code

def scale (S : ℕ) := (S+2).log2+1

theorem log_mono {a b : ℕ} (ha : 0<a) (h : a≤b) : a.log2≤b.log2 :=
  (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans h)

theorem paid (c : Circuit (Fin w)) : c.gates*scale c.gates≤(write c).length := by
  rw [size]
  have h : scale c.gates≤width w c.gates := Nat.add_le_add_right (log_mono (by omega) (by omega)) _
  have slab : scale c.gates≤6+2*width w c.gates := by omega
  exact (Nat.mul_le_mul_left c.gates slab).trans (by omega)

theorem inverse (g S u : ℕ) (used : u≤2*g+1) (fee : g*scale g≤S) : u*scale S≤8*(S+2) := by
  let t := (S+2).log2
  let h := t/2
  let b := 2^h
  have M : 2^t≤S+2 := Nat.log2_self_le (by omega)
  have hh : 2*h≤t ∧ t≤2*h+1 := by dsimp only [h]; omega
  have logs : scale S=t+1 := rfl
  have gu : g≤S := (Nat.le_mul_of_pos_right g (by unfold scale; omega)).trans fee
  by_cases small : g+2≤b
  · have ksmall : h<b := Nat.lt_two_pow_self
    have bits : t+1≤2*b := by omega
    have sq : b*b≤S+2 := by
      apply le_trans _ M
      show 2^h*2^h≤2^t
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [logs]
    have h1 : u≤2*b := by omega
    have h2 := Nat.mul_le_mul h1 bits
    nlinarith only [h2,sq]
  · have large : h≤(g+2).log2 := (Nat.le_log2 (by omega)).mpr (by change b≤_; omega)
    have kbound : t+1≤2*scale g := by unfold scale; omega
    have charged := Nat.mul_le_mul used kbound
    have mild : scale g≤S+3 := by unfold scale; have := Nat.log2_le_self (g+2); omega
    rw [logs]
    nlinarith only [charged,fee,mild]

theorem actual_exponent (c : Circuit (Fin w)) :
    (used c).length≤8*((write c).length+2)/scale (write c).length := by
  apply (Nat.le_div_iff_mul_le (show 0<scale (write c).length by unfold scale; omega)).mpr
  exact inverse c.gates _ _ (compact_exact c (fun _ => false)).1 (paid c)

theorem sublinear (c : Circuit (Fin w)) (k : ℕ)
    (big : 2^(24*k)≤(write c).length) : k*(used c).length≤(write c).length := by
  let S := (write c).length
  let u := (used c).length
  have pos : 0<S := (Nat.two_pow_pos _).trans_le big
  have digits : 24*k≤scale S := by
    unfold scale
    exact (Nat.le_log2 (by omega) |>.mpr (big.trans (Nat.le_add_right _ 2))).trans (Nat.le_succ _)
  have a : u*scale S≤8*(S+2) := inverse _ _ _ (compact_exact c (fun _ => false)).1 (paid c)
  have b := Nat.mul_le_mul_left u digits
  change k*u≤S
  nlinarith only [a,b,pos]

end Paper7.CircuitEncoding.Code
#print axioms Paper7.CircuitEncoding.Code.actual_exponent
#print axioms Paper7.CircuitEncoding.Code.sublinear
