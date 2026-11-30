import Paper7.AlgebraPermissionGaussianRun

/-! The recursive integer arrays and both un-divided cross products
are bounded on the actual run. Every denominator and every updated
entry is charged against a minor of the initial table. -/
namespace Paper7.PermissionGaussianWidth
open Matrix PermissionGaussianSchur PermissionGaussianMinors PermissionGaussianStep PermissionGaussianRun
open scoped Classical Matrix

def width (N b:ℕ):ℕ:=N*(b+Nat.clog 2 N)

theorem witnessed {Z:ZSquare N} {z:ℤ} (bound:Height Z b) (h:Witness Z t (z:ℚ)):|z|≤(2:ℤ)^width N b:=by
  obtain ⟨r,c,eq⟩:=h
  have same:(Z.submatrix r c).det=z:=by exact_mod_cast eq
  have dim:t≤N:=by simpa using Fintype.card_le_of_injective r r.injective
  have lo:Nat.clog 2 t≤Nat.clog 2 N:=Nat.clog_mono_right 2 dim
  rw [←same]
  have B:=PermissionTransferHeight.minor (Z.submatrix r c) b (fun i j=>bound (r i) (c j))
  rw [Fintype.card_fin] at B
  exact B.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul dim (Nat.add_le_add_left lo b)))

theorem state {Z:ZSquare N} {A:ZSquare n} (bound:Height Z b) (inv:Minors Z (divide A d) k d) (hd:d≠0):
    |d|≤(2:ℤ)^width N b ∧ Height A (width N b):=by
  refine ⟨witnessed bound (old_pivot inv),?_⟩
  intro i j
  have h:=cell inv i j
  have hd':(d:ℚ)≠0:=by exact_mod_cast hd
  have e:(d:ℚ)*divide A d i j=(A i j:ℚ):=by unfold divide;field_simp
  rw [e] at h;exact witnessed bound h

theorem temporary {A:ZSquare (n+1)} (hb:Height A W) (i j:Fin n):
    |A 0 0*A i.succ j.succ|≤(2:ℤ)^(2*W) ∧ |A i.succ 0*A 0 j.succ|≤(2:ℤ)^(2*W) ∧
      |numerator A i j|≤(2:ℤ)^(2*W+1):=by
  have part (a b c e:Fin (n+1)):|A a b*A c e|≤(2:ℤ)^(2*W):=by
    rw [abs_mul,show 2*W=W+W by omega,pow_add]
    exact mul_le_mul (hb a b) (hb c e) (abs_nonneg _) (by positivity)
  refine ⟨part ..,part ..,?_⟩
  have ab:=abs_add_le (A 0 0*A i.succ j.succ) (-(A i.succ 0*A 0 j.succ))
  rw [←sub_eq_add_neg,abs_neg] at ab
  rw [numerator,pow_succ]
  linarith [part 0 0 i.succ j.succ,part i.succ 0 0 j.succ]

/-- Checks the budgets along the same row choices and materialised arrays as run. -/
def Safe (W:ℕ) : (n:ℕ)→Table n→ℤ→Prop
  | 0,V,d=>|d|≤(2:ℤ)^W ∧ Height (get V) W
  | n+1,V,d=>|d|≤(2:ℤ)^W ∧ Height (get V) W ∧
    ∀r,pivotRow (get V)=some r→
      let B:=moved (get V) r
      (∀i j,d∣numerator B i j ∧ |numerator B i j|≤(2:ℤ)^(2*W+1)) ∧
      Safe W n (pack (step B d)) (B 0 0)

theorem safe {Z:ZSquare N} (hb:Height Z b) (n:ℕ) (V:Table n) (k:ℕ) (d:ℤ)
    (hd:d≠0) (inv:Minors Z (divide (get V) d) k d):Safe (width N b) n V d:=by
  have s:=state hb inv hd
  induction n generalizing d k with
  | zero=>exact s
  | succ n ih=>
    refine ⟨s.1,s.2,?_⟩
    intro r pick
    let B:=moved (get V) r
    have hp:B 0 0≠0:=by rw [show B 0 0=get V r 0 from leading ..];exact some_row pick
    have prev:Minors Z (divide B d) k d:=rows _ (Equiv.swap 0 r) inv
    have curr:=next prev hd hp
    have at_:Minors Z (divide (get (pack (step B d))) (B 0 0)) (k+1) (B 0 0):=by rw [get_pack];exact curr
    have bh:= (state hb prev hd).2
    exact ⟨fun i j=>⟨(entry prev hd hp i j).1,(temporary bh i j).2.2⟩,
      ih (pack (step B d)) (k+1) (B 0 0) hp at_ (state hb at_ hp)⟩

theorem original {Z:ZSquare N} (hb:Height Z b):Safe (width N b) N (pack Z) 1:=by
  exact safe hb N (pack Z) 0 1 (by decide) (by rw [get_pack];exact initial Z)

#print axioms temporary
#print axioms safe
#print axioms original
end Paper7.PermissionGaussianWidth
