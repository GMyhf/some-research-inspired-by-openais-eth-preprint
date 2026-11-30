import Paper7.MainUniformJetAddresses

/-! The actual rectangular tape implements all the requested polynomial
coefficients, with earlier child registers shared by every convolution. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag Polynomial
open scoped BigOperators Polynomial
variable {A:Type} [CommRing A] [Algebra ℚ A]

def atomValue (W:ℕ) (x:ℕ→A) (a:Arg):A:=a.dag.value W x 0

theorem atom_bank (W:ℕ) (x b:ℕ→A) (a:Arg):a.dag.value W x b=atomValue W x a:=by cases a <;>rfl

def atomPoly (W:ℕ) (x:ℕ→A) (v:Fin J→Arg):A[X]:=∑j:Fin J,Polynomial.monomial j.val (atomValue W x (v j))

theorem atom_coeff (W:ℕ) (x:ℕ→A) (v:Fin J→Arg) (j:Fin J):(atomPoly W x v).coeff j.val=atomValue W x (v j):=by
  simp only [atomPoly,finset_sum_coeff,coeff_monomial,Fin.val_inj]
  simp

def meaning (W:ℕ) (x:ℕ→A): Term J → A[X]
  | .atom v=>atomPoly W x v
  | .binary false l r=>meaning W x l+meaning W x r
  | .binary true l r=>meaning W x l*meaning W x r

theorem leaf_value (W i:ℕ) (v:Fin J→Arg) (x b:ℕ→A) (j:Fin J):value W i (.leaf v) x b j=(atomPoly W x v).coeff j.val:=by
  simp [value,seed,Row.value,factors,zero_value,atom_coeff,atom_bank]

theorem add_value (W i r:ℕ) (x b:ℕ→A) (j:Fin J):value W i (.op false r) x b j=
    b (reg J (i-(r+1)) j.val)+b (reg J (i-1) j.val):=by
  simp [value,seed,Row.value,factors,zero_value]
  rfl

theorem multiply_value (W i r:ℕ) (x b:ℕ→A) (l t:A[X])
    (left:∀h:Fin J,b (reg J (i-(r+1)) h.val)=l.coeff h.val)
    (right:∀h:Fin J,b (reg J (i-1) h.val)=t.coeff h.val) (j:Fin J):
    value W i (.op true r) x b j=(l*t).coeff j.val:=by
  simp only [value,seed,Row.value,Bool.false_eq_true,if_false,zero_value,add_zero,zero_add,coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c=>l.coeff a*t.coeff c)]
  let F:=fun z:ℕ=>((factors W i (.op true r) j z).1.value W x b)*((factors W i (.op true r) j z).2.value W x b)
  change ∑z∈Finset.range J,F z=_
  have lower:Finset.range (j.val+1)⊆Finset.range J:=Finset.range_mono j.isLt
  have use:=Finset.sum_subset (f:=F) lower (by
    intro z _ nz;have above:¬z≤j.val:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using nz
    simp only [F,factors,if_neg above,zero_value,mul_zero])
  rw [←use]
  apply Finset.sum_congr rfl;intro z hz
  have ok:=Nat.le_of_lt_succ (Finset.mem_range.mp hz)
  simp only [F,factors,if_pos ok,Atom.value]
  rw [left ⟨z,ok.trans_lt j.isLt⟩,right ⟨j.val-z,(Nat.sub_le _ _).trans_lt j.isLt⟩]
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.leaf_value
#print axioms Paper7.MainUniform.JetCompilation.multiply_value
