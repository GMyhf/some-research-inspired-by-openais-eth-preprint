import Paper7.NormalBarrierBalancedWitnessFull

/-! Cardinal obstructions for the sparse padded example. Walsh inversion
at an accepting point directly bounds the actual spectral support of a
nonempty zero–one function. Flat and rank bounds use actual translated
subspaces of accepting ordinary inputs. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSparse
open QuadraticVerifier TraceSlices WitnessSampling
open scoped BigOperators Classical

theorem card_accept (C : X d → Bool) : Fintype.card {x // C x=true}=accepted C := by
  rw [Fintype.card_subtype,Finset.card_filter,accepted]

theorem uncertainty (C : X d → Bool) (y : X d) (hy : C y=true) :
    2^d ≤ (spectrum C).card*accepted C := by
  have bound (f : Form d) : walshCoeff C f * phase (f y) ≤ (accepted C:ℤ) := by
    simp only [walshCoeff,Finset.sum_mul,accepted,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply Finset.sum_le_sum
    intro x _
    by_cases a : C x=true
    · simp only [a,if_true,one_mul]
      unfold phase; split_ifs <;> norm_num
    · simp [a]
  have sum := Finset.sum_le_sum (fun f (_ : f∈spectrum C) => bound f)
  simp only [supported_inversion,hy,if_true,mul_one,Finset.sum_const,nsmul_eq_mul] at sum
  exact_mod_cast sum

theorem coset_density (C : X d → Bool) (P : Submodule F (X d)) (x : X d)
    (yes : ∀ v∈P, C (v+x)=true) : 2^d ≤ accepted C*2^(Module.finrank F (X d ⧸ P)) := by
  let inject (v : P) : {y // C y=true} := ⟨v.val+x,yes v.val v.property⟩
  have inj : Function.Injective inject := fun u v eq =>
    Subtype.ext (add_right_cancel (congrArg Subtype.val eq))
  have cnt := Fintype.card_le_of_injective _ inj
  rw [card_accept,Module.card_eq_pow_finrank (K:=F) (V:=P),ZMod.card] at cnt
  have dims := P.finrank_quotient_add_finrank (R:=F)
  rw [show Module.finrank F (X d)=d from Module.finrank_fin_fun F] at dims
  calc
    2^d = 2^(Module.finrank F P) * 2^(Module.finrank F (X d ⧸ P)) := by rw [←pow_add,add_comm,dims]
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

theorem flat_density (C : X d → Bool) (A : AffineSubspace F (X d))
    (hA : (A : Set (X d)).Nonempty) (yes : ∀ x∈A, C x=true) :
    2^d ≤ accepted C*2^(Module.finrank F (X d ⧸ A.direction)) := by
  obtain ⟨x,hx⟩ := hA
  exact coset_density C A.direction x (fun _ hv => yes _ (AffineSubspace.vadd_mem_of_mem_direction hv hx))

theorem quotient_density (C : X d → Bool) (x : X d) (hit : C x=true)
    (L : X d →ₗ[F] X r) (g : X r → Bool) (rep : ∀ y, C y=g (L y)) :
    2^d ≤ accepted C*2^r := by
  have coset (v : X d) (hv : v∈(LinearMap.ker L)) : C (v+x)=true := by
    rw [rep,map_add,LinearMap.mem_ker.mp hv,zero_add,←rep,hit]
  have cap : Module.finrank F (X d ⧸ (LinearMap.ker L)) ≤ r := by
    have rank := L.quotKerEquivRange.finrank_eq
    have le := Submodule.finrank_le (LinearMap.range L)
    rwa [←rank,show Module.finrank F (X r)=r from Module.finrank_fin_fun F] at le
  exact (coset_density C (LinearMap.ker L) x coset).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap))

abbrev Frame (w : ℕ) := X (2*w) ≃ᵃ[F] X w × X w

def raw (W : Finset (Finset (Fin w))) (v : X w × X w) : Bool :=
  decide ((WitnessSampling.coordinates w).symm (v.1+v.2)∈W)

def bit (W : Finset (Finset (Fin w))) (E : Frame w) (z : X (2*w)) := raw W (E z)

def accepts (W : Finset (Finset (Fin w))) (E : Frame w) :
    {z // bit W E z=true} ≃ X w × ↥W where
  toFun z := ((E z.val).1,⟨(WitnessSampling.coordinates w).symm ((E z.val).1+(E z.val).2),
    by simpa [bit,raw] using z.property⟩)
  invFun t := ⟨E.symm (t.1,WitnessSampling.coordinates w t.2.val-t.1),by simp [bit,raw]⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv t := by
    ext
    · simp
    · simp

theorem count (W : Finset (Finset (Fin w))) (E : Frame w) : accepted (bit W E)=2^w*W.card := by
  rw [←card_accept,Fintype.card_congr (accepts W E),Fintype.card_prod,card_cube,Fintype.card_coe]

theorem frame_exists (w : ℕ) : Nonempty (Frame w) := by
  have dims : Module.finrank F (X (2*w)) = Module.finrank F (X w × X w) := by
    simp only [X,Module.finrank_prod,Module.finrank_fin_fun]; omega
  exact ⟨(LinearEquiv.ofFinrankEq _ _ dims).toAffineEquiv⟩

theorem nonempty (W : Finset (Finset (Fin w))) (ne : W.Nonempty) (E : Frame w) :
    ∃ z, bit W E z=true := by
  obtain ⟨u,hu⟩ := ne
  let z := (accepts W E).symm (0,⟨u,hu⟩)
  exact ⟨z.val,z.property⟩

theorem cancel (w b k : ℕ) (h : 2^(2*w)≤2^w*b*k) : 2^w≤b*k := by
  rw [two_mul,pow_add,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem limits (W : Finset (Finset (Fin w))) (ne : W.Nonempty) (E : Frame w) :
    let C := bit W E
    accepted C=2^w*W.card ∧ 2^w ≤ W.card*(spectrum C).card ∧
    (∀ (A : AffineSubspace F (X (2*w))), (A : Set (X (2*w))).Nonempty →
      (∀ z∈A, C z=true) → 2^w ≤ W.card*2^(Module.finrank F (X (2*w) ⧸ A.direction))) ∧
    (∀ (r : ℕ) (L : X (2*w) →ₗ[F] X r) (g : X r → Bool),
      (∀ z, C z=g (L z)) → 2^w≤W.card*2^r) := by
  obtain ⟨x,hx⟩ := nonempty W ne E
  have eq := count W E
  refine ⟨eq,cancel _ _ _ ?_,?_,?_⟩
  · have u := uncertainty (bit W E) x hx
    rwa [eq,mul_comm _ (2^w*W.card)] at u
  · intro A ha yes
    apply cancel
    rw [←eq]
    exact flat_density _ A ha yes
  · intro r L g rep
    apply cancel
    rw [←eq]
    exact quotient_density (bit W E) x hx L g rep

end Paper7.NormalBarrier.WitnessSparse

#print axioms Paper7.NormalBarrier.WitnessSparse.uncertainty
#print axioms Paper7.NormalBarrier.WitnessSparse.limits
