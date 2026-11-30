import Paper7.AlgebraSeatedNetwork
import Mathlib.Data.Nat.Log

/-! Exact root size and power-of-two padding arithmetic for the printed
ordinary-clause menu, including the quantitative crossover for every
fixed original degree. -/

namespace Paper7.SourceSchedule

open SourceSeats

def level (s₀ m₀:ℕ) := Nat.clog 2 (64*(s₀+m₀+2))
def bits (k:ℕ) := 2*(k/131072)
def physical (k:ℕ) := 3*2^(k-2)
def classes (k:ℕ) := 64^(2*bits k)
def copies (k:ℕ) := 3*2^(k-4-13*bits k)
def height (k:ℕ) := copies k*4*2^(bits k)

theorem classes_pow (k:ℕ) : classes k=2^(12*bits k) := by
  change (2^6:ℕ)^(2*bits k)=_
  rw [←pow_mul];congr 1;ring

theorem actual_size {k:ℕ} (hk:4+13*bits k≤k) : classes k*height k=physical k := by
  have e:12*bits k+(k-4-13*bits k)+2+bits k=k-2 := by omega
  rw [classes_pow,height,copies,physical,←e]
  simp only [pow_add]
  ring

theorem level_large {s₀ m₀:ℕ} : 6≤level s₀ m₀ := by
  change 5<Nat.clog 2 (64*(s₀+m₀+2))
  apply (Nat.lt_clog_iff_pow_lt (by decide)).mpr
  norm_num;omega

theorem volume (s₀ m₀:ℕ) : 48*(s₀+m₀+2)≤physical (level s₀ m₀) := by
  let k:=level s₀ m₀
  have hh:=Nat.le_pow_clog (by decide : 1<2) (64*(s₀+m₀+2))
  change 64*(s₀+m₀+2)≤2^k at hh
  have hk:6≤k:=level_large
  have e:k-2+2=k:=by omega
  rw [←e,pow_add] at hh
  change 48*(s₀+m₀+2)≤3*2^(k-2)
  norm_num at hh;omega

theorem original_size (s₀ m₀:ℕ) (s:ℕ) (balance:s+m₀=physical (level s₀ m₀)+s₀) :
    Nat.clog 2 s=level s₀ m₀ := by
  let k:=level s₀ m₀
  have hk:6≤k:=level_large
  have vol:=volume s₀ m₀
  change 48*(s₀+m₀+2)≤3*2^(k-2) at vol
  change s+m₀=3*2^(k-2)+s₀ at balance
  have e:k-2+2=k:=by omega
  have f:k-2+1=k-1:=by omega
  have high:s≤2^k := by rw [←e,pow_add];norm_num;omega
  have low:2^(k-1)<s := by rw [←f,pow_succ];omega
  have ub:Nat.clog 2 s≤k:=(Nat.clog_le_iff_le_pow (by decide)).mpr high
  have lb:k-1<Nat.clog 2 s:=(Nat.lt_clog_iff_pow_lt (by decide)).mpr low
  change Nat.clog 2 s=k;omega

/-- An explicit input-independent cutoff. Once the printed log-size
passes it, every full cell has far more new slots than its collision
fluctuation, including the fixed degree constant. -/
def cutoff (Δ:ℕ) := max 131072 (32*(Nat.clog 2 (Δ+1)+16))

theorem room {k Δ:ℕ} (big:cutoff Δ≤k) :
    0<bits k ∧ 4+13*bits k≤k ∧ 12+Nat.clog 2 (Δ+1)+24*bits k≤k := by
  unfold cutoff bits at *;omega

theorem sparse {s₀ m₀ Δ:ℕ} (big:cutoff Δ≤level s₀ m₀) :
    (2:ℚ)*m₀*Δ < ((height (level s₀ m₀):ℚ)/24)^2 := by
  let k:=level s₀ m₀
  let A:=bits k
  let e:=Nat.clog 2 (Δ+1)
  have lo:=room big
  have h1:4+13*A≤k:=lo.2.1
  have h2:12+e+24*A≤k:=lo.2.2
  have md:m₀≤2^k:=(show m₀≤64*(s₀+m₀+2) by omega).trans (Nat.le_pow_clog (by decide) _)
  have dd:Δ≤2^e:=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have exp : k-4-13*A+2+A=k-2-12*A:=by omega
  have ah:height k=3*2^(k-2-12*A) := by
    change 3*2^(k-4-13*A)*4*2^A=_
    rw [←exp,pow_add,pow_add];ring
  have e1:7+k+e< (k-2-12*A)+(k-2-12*A):=by omega
  have compare:2^(7+k+e)<2^((k-2-12*A)+(k-2-12*A)) :=
    Nat.pow_lt_pow_right (by decide) e1
  rw [pow_add,pow_add,pow_add] at compare
  have natbound : 128*m₀*Δ<2^(k-2-12*A)*2^(k-2-12*A) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 128 md) dd).trans_lt compare
  change (2:ℚ)*m₀*Δ<((height k:ℚ)/24)^2
  rw [ah]
  push_cast
  have qr : (128:ℚ)*m₀*Δ<(2:ℚ)^(k-2-12*A)*2^(k-2-12*A) := by exact_mod_cast natbound
  nlinarith only [qr]

theorem density {s₀ m₀ Δ:ℕ} (big:cutoff Δ≤level s₀ m₀) :
    (m₀:ℚ)/classes (level s₀ m₀)≤height (level s₀ m₀)/48 := by
  let k:=level s₀ m₀
  have h:=actual_size (room big).2.1
  have vol:=volume s₀ m₀
  have nat:48*m₀≤classes k*height k:=(show 48*m₀≤48*(s₀+m₀+2) by omega).trans (h ▸ vol)
  have D:0<classes k:=by unfold classes;positivity
  have qq:(48:ℚ)*m₀≤(classes k:ℚ)*height k:=by exact_mod_cast nat
  change (m₀:ℚ)/classes k≤height k/48
  apply (div_le_div_iff₀ (by exact_mod_cast D) (by norm_num)).mpr
  simpa only [mul_comm] using qq

#print axioms actual_size
#print axioms volume
#print axioms original_size
#print axioms room
#print axioms sparse
#print axioms density

end Paper7.SourceSchedule
