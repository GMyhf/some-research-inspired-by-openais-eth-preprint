import Paper7.AlgebraSmithProfile

/-! A public common division on the same Cartesian tests. The numerator
and denominator levels are compared via an arbitrary actual precursor
lift, and both n and length are covered at every admissible precision. -/

namespace Paper7.Filtered

open SmallBall AlgebraCapacity
open scoped BigOperators Matrix

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : O} {p m n : ℕ}

def wordScale (π : O) (d : ℕ) {p m n : ℕ} (M : Matrix (Fin m) (Fin n) (DVRWord O p)) :=
  (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^d)) • M

theorem scale_profile (hπ : Irreducible π) (d : ℕ) (H : Matrix (Fin m) (Fin n) (DVRWord O p))
    (t : WordSmith π p H) (u : WordSmith π p (wordScale π d H)) (s : ℕ) (hpos : 0<s) (hs : s≤p) :
    u.visible s=t.visible (s-d) := by
  classical
  let f := truncate (O:=O) hs
  let c := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s) (π^d)
  let w (i : Fin t.k) := c*f (t.weight i)
  let res : DVRWord O s→+*IsLocalRing.ResidueField O := Ideal.Quotient.factor (Ideal.pow_le_self hpos.ne')
  have det (x : DVRWord O s) (hx : res x≠0) : IsUnit x := by
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (dvr_word_unit_iff s hpos v).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit v).mp hx)
  letI : IsPrincipalIdealRing (DVRWord O s) := IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  have hd := diagonal_least res det w
  have ho : t.outerInv.map f*t.outer.map f=1 := by
    rw [← Matrix.map_mul,t.outer_left_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hi : t.inner.map f*t.innerInv.map f=1 := by
    rw [← Matrix.map_mul,t.inner_right_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hM : H.map f=t.outer.map f*Matrix.diagonal (fun i => f (t.weight i))*t.inner.map f := by
    calc
      _=(t.outer*Matrix.diagonal t.weight*t.inner).map f := congrArg (fun X => X.map f) t.full_decomposition
      _=_ := by simp [Matrix.map_mul,Matrix.diagonal_map (map_zero f)]
  have hm : (wordScale π d H).map f=t.outer.map f*Matrix.diagonal w*t.inner.map f := by
    have h₁ : (wordScale π d H).map f=c • H.map f := by
      ext i j; change f (_*H i j)=_; rw [map_mul]; rfl
    rw [h₁,hM]
    have hdg : Matrix.diagonal w=c • Matrix.diagonal (fun i => f (t.weight i)) := by
      ext i j; by_cases h : i=j <;> simp [h,w,Matrix.smul_apply,smul_eq_mul]
    rw [hdg,Matrix.mul_smul,Matrix.smul_mul]
  have he : {k | Factors ((wordScale π d H).map f) k}={k | Factors (Matrix.diagonal w) k} := by
    ext k; exact (congrArg (fun X => Factors X k) hm).to_iff.trans (factors_split_iff _ _ _ _ ho hi _)
  have hh := u.inner_rank hπ s hpos hs
  change IsLeast {k | Factors ((wordScale π d H).map f) k} _ at hh
  rw [he] at hh
  rw [hh.unique hd]
  unfold WordSmith.visible
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  have hco : w i=Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s) (π^(d+t.exponent i))*f (t.unit i) := by
    dsimp only [w,c]
    rw [t.coefficient,map_mul, pow_add,map_mul]
    change _*(_*_)=(_*_)*_
    rw [mul_assoc]; simp only [f,truncate,Ideal.Quotient.factor_mk]
  have hu : IsUnit (f (t.unit i)) := (t.unit i).isUnit.map _
  have hz : w i=0 ↔ Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s) (π^(d+t.exponent i))=0 := by
    rw [hco]
    constructor
    · intro h; apply hu.mul_left_injective; simpa using h
    · intro h; rw [h,zero_mul]
  rw [ne_eq,hz,word_zero_iff hπ,←IsDiscreteValuationRing.addVal_le_iff_dvd,hπ.addVal_pow,hπ.addVal_pow]
  change ¬(s:ℕ∞)≤(↑(d+t.exponent i):ℕ∞) ↔ _
  rw [ENat.coe_le_coe]
  omega

theorem quotient_profile (hπ : Irreducible π) {d : ℕ} (H : Matrix (Fin m) (Fin n) (DVRWord O (p+d)))
    (M : Matrix (Fin m) (Fin n) (DVRWord O p)) (hm : M=H.map (truncate (O:=O) (by omega : p≤p+d)))
    (t : WordSmith π (p+d) H) (v : WordSmith π p M) (s : ℕ) (hpos : 0<s) (hs : s≤p) :
    t.visible s=v.visible s := by
  let f := truncate (O:=O) (by omega : s≤p+d)
  let g := truncate (O:=O) hs
  have hh : H.map f=M.map g := by
    ext i j
    rw [hm]
    simp only [Matrix.map_apply,f,g,truncate,Ideal.Quotient.factor_comp_apply]
  have h₁ := t.inner_rank hπ s hpos (by omega : s≤p+d)
  have h₂ := v.inner_rank hπ s hpos hs
  change IsLeast {k | Factors (H.map f) k} _ at h₁
  rw [hh] at h₁
  exact h₁.unique h₂

theorem public_division (hπ : Irreducible π) (d : ℕ) (H N : Matrix (Fin m) (Fin n) (DVRWord O (p+d)))
    (M : Matrix (Fin m) (Fin n) (DVRWord O p)) (hm : M=H.map (truncate (O:=O) (by omega : p≤p+d)))
    (hn : N=wordScale π d H) (u : WordSmith π (p+d) N) (v : WordSmith π p M)
    (s : ℕ) (hs : s≤p) : u.visible (s+d)=v.visible s ∧ u.lengthAt (s+d)=v.lengthAt s := by
  subst N
  let t := computeSmith hπ (p+d) H
  have zeroVis {p' : ℕ} {X : Matrix (Fin m) (Fin n) (DVRWord O p')} (x : WordSmith π p' X) :
      x.visible 0=0 := by simp [WordSmith.visible]
  have hv (a : ℕ) (ha : 0<a) (hab : a≤p) : u.visible (a+d)=v.visible a := by
    rw [scale_profile hπ d H t u _ (by omega) (by omega),Nat.add_sub_cancel]
    exact quotient_profile hπ H M hm t v _ ha hab
  have hsmall (a : ℕ) (ha : a≤d) : u.visible a=0 := by
    by_cases hh : a=0
    · subst a; exact zeroVis u
    · rw [scale_profile hπ d H t u a (by omega) (by omega),Nat.sub_eq_zero_of_le ha,zeroVis]
  have hbase : u.lengthAt d=0 := by
    rw [WordSmith.length_sum]
    exact Finset.sum_eq_zero fun a ha => hsmall (a+1) (Finset.mem_range.mp ha)
  have hlen (a : ℕ) (ha : a≤p) : u.lengthAt (a+d)=v.lengthAt a := by
    induction a with
    | zero => simpa [WordSmith.lengthAt] using hbase
    | succ a ih =>
      rw [show a+1+d=(a+d)+1 by omega,WordSmith.length_succ,WordSmith.length_succ,ih (by omega)]
      rw [show a+d+1=(a+1)+d by omega,hv _ (by omega) ha]
  refine ⟨?_,hlen s hs⟩
  by_cases hh : s=0
  · subst s; simpa [zeroVis] using hsmall d le_rfl
  · exact hv s (by omega) hs

#print axioms scale_profile
#print axioms quotient_profile
#print axioms public_division

end Paper7.Filtered
