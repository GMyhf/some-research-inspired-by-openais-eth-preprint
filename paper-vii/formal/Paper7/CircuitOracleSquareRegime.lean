import Paper7.CircuitOracleStages
import Paper7.CircuitLanguageRoot

/-! The concrete square-root padding of C6a. The candidate advice
contains all payloads of length at most floor(w/4)^2, and the true
stage clock dominates every constant multiple of 2^(n^(1/4)). -/

namespace Paper7.CircuitLanguages.Relativized.Stage.Square

def width (n : ℕ) := Fields.root 1 n
def exponent (n : ℕ) := width n/4
def time (n : ℕ) := 2^exponent n
def descriptions (n : ℕ) := (exponent n)^2

theorem size (n : ℕ) : n≤(width n)^2 ∧ ∀d,n≤d^2 → width n≤d := Fields.minima 1 n

private theorem exp_dominates (m : ℕ) (hm : 32≤m) : 2*(4*m+3)^2+2+(4*m+3)≤2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith only [ih,hm,Nat.mul_le_mul_left m hm]

theorem wide (n v : ℕ) (large : v^2≤n) : v≤width n := by
  by_contra! h
  exact (Nat.not_lt_of_ge large) ((size n).1.trans_lt (Nat.pow_lt_pow_left h (by decide : 2≠0)))

theorem bounds (P : Scheme) (padding : ∀z,2^width z.length≤P.pad z) (n : ℕ) (large : 16384≤n) :
    Bounds P n (width n) (descriptions n) (time n) := by
  let w := width n
  let m := exponent n
  have wh : 128≤w := wide n 128 large
  have mh : 32≤m := by dsimp only [m,exponent]; change 32≤w/4; omega
  have upper : w≤4*m+3 := by dsimp only [m,exponent]; omega
  have lower : 4*m≤w := by dsimp only [m,exponent]; omega
  have nw : n≤w^2 := (size n).1
  have wN : w≤n := (size n).2 _ (by nlinarith only [large])
  have mp : m≤n := by omega
  have step := exp_dominates m mh
  have ws := Nat.pow_le_pow_left upper 2
  have fit : 2*n+2+w≤2^m := by omega
  have exponentGap : m^2+8≤n := by
    have wm : w-1<w := by omega
    have miss : (w-1)^2<n := Nat.lt_of_not_ge (fun bad => (Nat.not_le_of_gt wm) ((size n).2 _ bad))
    have delta : m+3≤w-1 := by omega
    have h := Nat.pow_le_pow_left delta 2
    nlinarith only [h,miss,mh]
  refine ⟨wh,?_,?_,Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by simp [exponent]),?_,fit⟩
  · have q := Nat.pow_le_pow_right (by decide : 0<2) mp
    have m16 : 16*w≤2^m := by nlinarith only [step,upper,Nat.mul_self_le_mul_self (show 32≤m from mh)]
    exact m16.trans q
  · unfold Coding.count descriptions
    change 128*(2^(m^2+1)-1)≤2^n
    have h := Nat.mul_le_mul_left 128 (Nat.sub_le (2^(m^2+1)) 1)
    have eq : 128*2^(m^2+1)=2^(m^2+8) := by
      change 2^7*2^(m^2+1)=_
      rw [←pow_add,show 7+(m^2+1)=m^2+8 by omega]
    exact h.trans (eq.le.trans (Nat.pow_le_pow_right (by decide) exponentGap))
  · intro z small
    have guard := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((padding z).trans small)
    exact (size z.length).1.trans (Nat.pow_le_pow_left guard 2)

def regime (P : Scheme) (padding : ∀z,2^width z.length≤P.pad z) : Regime P :=
  ⟨width,descriptions,time,16384,bounds P padding⟩

theorem quarter_slack (n K : ℕ) (large : (128+8*K)^2≤n) :
    Fields.root 3 n+K≤exponent n := by
  have b := wide n (128+8*K) large
  let w := width n
  let d := w/8
  have dh : 16≤d := by dsimp [d,w]; omega
  have wmax : w≤8*d+7 := by dsimp [d]; omega
  have wd : w≤d^2 := by
    have square := Nat.mul_le_mul_left d (show 16≤d from dh)
    nlinarith only [square,wmax,dh]
  have n4 : n≤d^4 := by
    have a := (size n).1.trans (Nat.pow_le_pow_left wd 2)
    simpa [←pow_mul] using a
  have fourth := (Fields.minima 3 n).2 d n4
  change Fields.root 3 n+K≤w/4
  change 128+8*K≤w at b
  dsimp only [d] at fourth
  omega

end Paper7.CircuitLanguages.Relativized.Stage.Square
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Square.bounds
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Square.quarter_slack
