import Paper7.NormalBarrierSparseWalshCICondenserNeighbors
import Paper7.CircuitLanguageFields

/-! Integer parameter choices for any fixed inverse expansion error c
and positive tradeoff t. The seed field degree is even, and the number
of output bins has exponent 1+1/t in s. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters
open CircuitLanguages Fields

def budget (c w : ℕ) := 3*c*(w+4)^2+1
def a (c w : ℕ) := width (budget c w)
def b (t c w : ℕ) := 2*t*a c w
def d (t c w : ℕ) := 2*(t+1)*a c w
def κ (s : ℕ) := s.log2+3
def m (t c w s : ℕ) := κ s/b t c w+1
def q (t c w : ℕ) := 2^d t c w
def u (t c w : ℕ) := 2^b t c w
def bins (t c w s : ℕ) := 2^(d t c w*m t c w s)

theorem up (t c w : ℕ) : 0<u t c w := Nat.two_pow_pos _
theorem bp (tpos : 0<t) (c w : ℕ) : 0<b t c w := by unfold b a width;positivity
theorem even_degree (t c w : ℕ) : Even (d t c w) ∧ 0<d t c w := by
  have eq : d t c w=(t+1)*a c w+(t+1)*a c w := by unfold d;ring
  exact ⟨⟨_,eq⟩,by unfold d a width;positivity⟩

theorem seed_bound (t c w : ℕ) : q t c w≤(2*budget c w)^(2*(t+1)) := by
  have bp' : budget c w≠0 := by unfold budget;omega
  have upper : 2^a c w≤2*budget c w := by
    unfold a width
    rw [Nat.log2_eq_log_two,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 bp')
  rw [q,d,Nat.mul_comm (2*(t+1)) _,pow_mul]
  exact Nat.pow_le_pow_left upper _

theorem entropy (pos : 0<s) (bound : s≤2^w) :
    4*s≤2^κ s ∧ 2^κ s≤8*s ∧ κ s≤w+3 := by
  have lower : 2^s.log2≤s := by rw [Nat.log2_eq_log_two];exact Nat.pow_log_le_self 2 pos.ne'
  have upper := width_pos s
  change s<2^(s.log2+1) at upper
  have sw := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (lower.trans bound)
  unfold κ
  rw [pow_add]
  norm_num at *
  omega

theorem capacity (tpos : 0<t) (c w s : ℕ) : 2^κ s≤(u t c w)^m t c w s := by
  rw [u,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have div:=Nat.mod_add_div (κ s) (b t c w)
  have rem:=Nat.mod_lt (κ s) (bp tpos c w)
  unfold m;rw [Nat.mul_add,Nat.mul_one];omega

theorem loss (t c w s n : ℕ) (spos : 0<s) (scap : s≤2^w) (ncap : n≤3*(w+1)) :
    c*(m t c w s*((u t c w-1)*(n-1))) ≤ q t c w := by
  let U:=u t c w
  have small := (entropy spos scap).2.2
  have mm : m t c w s≤w+4 := (Nat.add_le_add_right (Nat.div_le_self ..) _).trans (by omega)
  have degree : n-1≤3*(w+4) := by omega
  have part : m t c w s*((U-1)*(n-1)) ≤ (w+4)*(U*(3*(w+4))) :=
    Nat.mul_le_mul mm (Nat.mul_le_mul (Nat.sub_le ..) degree)
  have base : c*((w+4)*(U*(3*(w+4))))≤U*budget c w := by unfold budget;nlinarith
  have room := (Nat.mul_le_mul_left U (width_pos (budget c w)).le)
  have split_ : d t c w=b t c w+2*a c w := by unfold d b;ring
  have exponent : a c w≤2*a c w := by omega
  have last : U*2^a c w≤q t c w := by
    rw [q,split_,pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponent)
  exact ((Nat.mul_le_mul_left c part).trans base).trans (room.trans last)

theorem bins_root (t c w s : ℕ) (spos : 0<s) (scap : s≤2^w) :
    (bins t c w s)^t≤(q t c w)^t*(8*s)^(t+1) := by
  have lower := Nat.div_mul_le_self (κ s) (b t c w)
  have ratio : d t c w*t=b t c w*(t+1) := by unfold b d;ring
  have exp : d t c w*m t c w s*t≤d t c w*t+κ s*(t+1) := by
    unfold m
    calc
      _=d t c w*t+((κ s/b t c w)*b t c w)*(t+1) := by rw [Nat.mul_assoc (κ s/b t c w) (b t c w) (t+1),←ratio];ring
      _≤_ := Nat.add_le_add_left (Nat.mul_le_mul_right _ lower) _
  have raw : (bins t c w s)^t≤(q t c w)^t*(2^κ s)^(t+1) := by
    unfold bins q
    simp only [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) exp
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (entropy spos scap).2.1 _))

end Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters.bins_root
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters.loss
