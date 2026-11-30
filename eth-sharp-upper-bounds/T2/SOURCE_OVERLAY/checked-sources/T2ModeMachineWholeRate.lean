import T2ModeMachineSweepAbsorb
import Paper7.ReductionPolynomialSize

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files ReductionLanguages

/-- Every coefficient here is fixed before raw input and mode selection. -/
structure WholeTariff where
  I : Nat
  i : Nat
  A : Nat
  e : Nat
  B : Nat
  b : Nat
  C : Nat
  d : Nat
  F : Nat
  f : Nat
  G : Nat
  g : Nat
  O : Nat
  u : Nat

def WholeTariff.init (c : WholeTariff) (x : Nat) := c.I*(x+1)^c.i
def WholeTariff.p (c : WholeTariff) (l : Nat) := c.A*(l+2)^c.e
def WholeTariff.q (c : WholeTariff) (l : Nat) := c.B*(c.G*(l+2)^c.g+1)^c.b
def WholeTariff.r (c : WholeTariff) (l : Nat) := c.C*(c.G*(l+2)^c.g+(l+1)+1)^c.d
def WholeTariff.s (c : WholeTariff) (l : Nat) := c.F*(l+1)^c.f
def WholeTariff.last (c : WholeTariff) (l : Nat) := c.O*(l+1)^c.u

def WholeTariff.time (c : WholeTariff) (x l width T : Nat) :=
  c.init x+1+(c.s l+2^width*(116*(l+1)+28*(c.p l+1+c.r l+c.q l+T)))+1+c.last l

def WholeTariff.radius (c : WholeTariff) (x l W : Nat) :=
  max (max (c.init x) (c.s l+16*max (c.p l) (c.r l+(c.q l+W)))) (c.last l)

/-- Use real exponents directly: no rounded callback exponent, equal
mode runtimes, or exponent rounding efficiency is assumed. -/
theorem real_guarded_time (setup overhead width R T : Nat) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (width_le : (width : ℝ) ≤ a)
    (local_clock : (T : ℝ) ≤ (R : ℝ)*(2 : ℝ)^b) :
    ((setup+2^width*(overhead+T) : Nat) : ℝ) ≤
      ((setup+overhead+R : Nat) : ℝ)*(2 : ℝ)^(a+b) := by
  have visits : (2 : ℝ)^width ≤ (2 : ℝ)^a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) width_le
  have oneB : 1 ≤ (2 : ℝ)^b := Real.one_le_rpow (by norm_num) hb
  have oneAB : 1 ≤ (2 : ℝ)^(a+b) := Real.one_le_rpow (by norm_num) (add_nonneg ha hb)
  have C : (overhead : ℝ)+(T : ℝ) ≤ ((overhead : ℝ)+(R : ℝ))*(2 : ℝ)^b := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) oneB) local_clock
  push_cast
  calc
    _ ≤ (setup : ℝ)*(2 : ℝ)^(a+b)+((2 : ℝ)^a)*(((overhead : ℝ)+R)*(2 : ℝ)^b) :=
      add_le_add (le_mul_of_one_le_right (by positivity) oneAB)
        (mul_le_mul visits C (by positivity) (by positivity))
    _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring

theorem WholeTariff.time_split (c : WholeTariff) (x l width T : Nat) :
    c.time x l width T = (c.init x+1+c.s l+1+c.last l)+
      2^width*((116*(l+1)+28*(c.p l+1+c.r l+c.q l))+28*T) := by
  unfold WholeTariff.time
  rw [Nat.mul_add 28 (c.p l+1+c.r l+c.q l) T]
  ac_rfl

/-- One fixed raw-size polynomial bounds both the time prefactor and
the whole live radius, for the exact cost formula of charged_branch.
Only exponent costs multiply along the rectangular sweep. -/
theorem WholeTariff.absorbed (c : WholeTariff) (H h R r : Nat)
    (D E : ℝ) (HD : 0 ≤ D) (HE : 0 ≤ E) :
    ∃ K z : Nat, ∀ (raw l width T W : Nat) (scale : ℝ), 0 ≤ scale →
      l+2 ≤ H*(raw+1)^h →
      (width : ℝ) ≤ D*scale →
      (T : ℝ) ≤ ((R*(raw+1)^r : Nat) : ℝ)*(2 : ℝ)^(E*scale) →
      W ≤ R*(raw+1)^r →
      (c.time raw l width T : ℝ) ≤ ((K*(raw+1)^z : Nat) : ℝ)*(2 : ℝ)^((D+E)*scale) ∧
      c.radius raw l W ≤ K*(raw+1)^z := by
  let U := fun x : Nat => H*(x+1)^h
  let V := fun x : Nat => R*(x+1)^r
  let P := fun x => c.A*(U x)^c.e
  let Q := fun x => c.B*(c.G*(U x)^c.g+1)^c.b
  let J := fun x => c.C*(c.G*(U x)^c.g+U x+1)^c.d
  let F := fun x => c.F*(U x)^c.f
  let O := fun x => c.O*(U x)^c.u
  let atime := fun x => c.init x+1+F x+1+O x+
    (116*U x+28*(P x+1+J x+Q x))+28*V x
  let space := fun x => c.init x+O x+F x+16*(P x+J x+Q x+V x)
  have polynomial : PolyBound (fun x => atime x+space x) := by
    dsimp [atime,space,U,V,P,Q,J,F,O,WholeTariff.init]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add |
      apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,z,poly⟩ := polynomial
  refine ⟨K,z,?_⟩
  intro raw l width T W scale hs length bits cost Wb
  have plus : l+1 ≤ U raw := by
    change l+2 ≤ U raw at length
    omega
  have p : c.p l ≤ P raw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left length _)
  have gm : c.G*(l+2)^c.g ≤ c.G*(U raw)^c.g :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left length _)
  have q : c.q l ≤ Q raw :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right gm _) _)
  have j : c.r l ≤ J raw :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add gm plus) _) _)
  have f : c.s l ≤ F raw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plus _)
  have o : c.last l ≤ O raw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plus _)
  have cp : c.p l+1+c.r l+c.q l ≤ P raw+1+J raw+Q raw :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right p _) j) q
  have overheadBound : 116*(l+1)+28*(c.p l+1+c.r l+c.q l) ≤
      116*U raw+28*(P raw+1+J raw+Q raw) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ plus) (Nat.mul_le_mul_left _ cp)
  have setup : c.init raw+1+c.s l+1+c.last l ≤ c.init raw+1+F raw+1+O raw :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left f _) _) o
  have timePoly : (c.init raw+1+c.s l+1+c.last l)+
      (116*(l+1)+28*(c.p l+1+c.r l+c.q l))+28*V raw ≤ K*(raw+1)^z :=
    (Nat.add_le_add_right (Nat.add_le_add setup overheadBound) _).trans
      (Nat.le_add_right (atime raw) (space raw) |>.trans (poly raw))
  have spPoly : c.radius raw l W ≤ K*(raw+1)^z := by
    have localRadius : c.p l+c.r l+c.q l+W ≤ P raw+J raw+Q raw+V raw :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p j) q) Wb
    have fee : c.init raw+c.last l+c.s l+16*(c.p l+c.r l+c.q l+W) ≤ space raw :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left o _) f) (Nat.mul_le_mul_left _ localRadius)
    exact (absorb_actual_branch_space (c.init raw) (c.last l) (c.s l)
      (c.p l) (c.q l) (c.r l) W).trans (fee.trans
      ((Nat.le_add_left (space raw) (atime raw)).trans (poly raw)))
  refine ⟨?_,spPoly⟩
  rw [c.time_split]
  have clock : ((28*T : Nat) : ℝ) ≤ ((28*V raw : Nat) : ℝ)*(2 : ℝ)^(E*scale) := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left cost (by norm_num)
  have charge := real_guarded_time (c.init raw+1+c.s l+1+c.last l)
    (116*(l+1)+28*(c.p l+1+c.r l+c.q l)) width (28*V raw) (28*T) (D*scale) (E*scale)
    (mul_nonneg HD hs) (mul_nonneg HE hs) bits clock
  rw [add_mul]
  exact charge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast timePoly) (by positivity))

#print axioms real_guarded_time
#print axioms WholeTariff.time_split
#print axioms WholeTariff.absorbed
end SharpETH.Compact.ModeTraversal