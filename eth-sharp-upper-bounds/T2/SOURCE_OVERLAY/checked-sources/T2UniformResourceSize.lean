import T2BothAllOfLive

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SharpETH.Ordinary
open Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open ETHSharpOuter.SparseDfs.Flower

private theorem poly_src_le (k a p : Nat) (i : SharpETH.Fixed.CanonicalDispatch.Input) (hw : widthOK k i) :
    a*((src i).length+1)^p ≤ (a*(8+12*k)^p)*(size i)^(2*p) := by
  calc
    _ ≤ a*((8+12*k)*(size i)^2)^p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (src_length_sq k i hw) _)
    _ = _ := by rw [mul_pow,pow_mul,mul_assoc]

/-- A fixed fallback numerical envelope for finitely many excluded declared
variable counts. It does not enumerate inputs or run this finite table. -/
private def finiteTimeFactor (R E : ℝ) (N : Nat) : Nat :=
  ∑ n ∈ Finset.range N, Nat.ceil ((2:ℝ)^(E+R*max 0 (generalScale n)))

private theorem finiteTimeFactor_le {R E : ℝ} {N n : Nat} (h : n < N) :
    (2:ℝ)^(E+R*max 0 (generalScale n)) ≤ (finiteTimeFactor R E N:ℝ) := by
  apply (Nat.le_ceil _).trans
  exact_mod_cast (Finset.single_le_sum (f := fun n : Nat =>
    Nat.ceil ((2:ℝ)^(E+R*max 0 (generalScale n))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h))

/-- Same single ordinary count solver for all bounded-width canonical inputs.
The polynomial prefactor is in n+m+1, and every fixed-density guarantee
also covers its small-input exceptions without choosing a new machine.
Its only computational premise is the named actual live-terminal solver. -/
theorem t2_both_size_all_of_live (k : Nat) (hk : 2 ≤ k) (D : Decider) (d : Fin D.k)
    (DT DW : Nat → Nat) (law : LeafRenderer.senderLeafLaw k D d DT DW)
    (c : ℝ) (hc : 0 ≤ c) (a s b w : Nat)
    (liveT : ∀ n, 20 ≤ n → (DT n:ℝ) ≤ (a:ℝ)*((n:ℝ)+1)^s*(2:ℝ)^(c*generalScale n))
    (liveW : ∀ n, 20 ≤ n → DW n ≤ b*(n+1)^w) :
    ∃ Z : Routine,
      (∃ A p B q : Nat, ∃ R E : ℝ, 0 ≤ R ∧ 0 ≤ E ∧
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
          ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*(size i:ℝ)^p*(2:ℝ)^(E+R*max 0 (generalScale i.n)) ∧
          Z.takes (src i) (out i) t (B*(size i)^q)) ∧
      (∀ δ : Nat, ∃ A p B q K : Nat,
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i → i.rows.length ≤ δ*i.n →
          ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*(size i:ℝ)^p*(2:ℝ)^(exponent k K i (δ:ℝ)) ∧
          Z.takes (src i) (out i) t (B*(size i)^q)) := by
  obtain ⟨Z,g,f⟩ := t2_both_all_of_live k hk D d DT DW law c hc a s b w liveT liveW
  obtain ⟨A,p,B,q,R,E,R0,E0,g⟩ := g
  let H := 8+12*k
  have grow (i : SharpETH.Fixed.CanonicalDispatch.Input) (S S' x y : Nat) (hs : S ≤ S') (hxy : x ≤ y) :
      S*(size i)^x ≤ S'*(size i)^y :=
    Nat.mul_le_mul hs (Nat.pow_le_pow_right (by unfold size; omega) hxy)
  refine ⟨Z,?_,?_⟩
  · refine ⟨A*H^p,2*p,B*H^q,2*q,R,E,R0,E0,?_⟩
    intro i canon hw
    obtain ⟨t,ht,ret⟩ := g i canon hw
    have timeB : (A:ℝ)*(((src i).length+1:Nat):ℝ)^p ≤
        ((A*H^p:Nat):ℝ)*(size i:ℝ)^(2*p) := by
      exact_mod_cast poly_src_le k A p i hw
    refine ⟨t,ht.trans (mul_le_mul_of_nonneg_right timeB (by positivity)),?_⟩
    unfold Routine.takes at ret ⊢
    exact space_mono ret (poly_src_le k B q i hw)
  · intro δ
    obtain ⟨C,u,F,v,K,tail⟩ := f δ
    let N : Nat := 2^(2^δ)
    let G := A*H^p*finiteTimeFactor R E N
    let J := C*H^u+G
    let J' := F*H^v+B*H^q
    let e := max (2*u) (2*p)
    let e' := max (2*v) (2*q)
    refine ⟨J,e,J',e',K,?_⟩
    intro i canon hw hδ
    by_cases hN : N ≤ i.n
    · obtain ⟨t,ht,ret⟩ := tail i canon hw hN hδ
      have timeB : (C:ℝ)*(((src i).length+1:Nat):ℝ)^u ≤ (J:ℝ)*(size i:ℝ)^e := by
        exact_mod_cast (poly_src_le k C u i hw).trans
          (grow i (C*H^u) J _ _ (Nat.le_add_right _ _) (le_max_left _ _))
      refine ⟨t,ht.trans (mul_le_mul_of_nonneg_right timeB (by positivity)),?_⟩
      unfold Routine.takes at ret ⊢
      exact space_mono ret ((poly_src_le k F v i hw).trans
        (grow i (F*H^v) J' _ _ (Nat.le_add_right _ _) (le_max_left _ _)))
    · obtain ⟨t,ht,ret⟩ := g i canon hw
      have timeB : (A:ℝ)*(((src i).length+1:Nat):ℝ)^p ≤
          ((A*H^p:Nat):ℝ)*(size i:ℝ)^(2*p) := by
        exact_mod_cast poly_src_le k A p i hw
      have tB : (t:ℝ) ≤ (G:ℝ)*(size i:ℝ)^(2*p) := by
        calc
          _ ≤ _ := ht
          _ ≤ (((A*H^p:Nat):ℝ)*(size i:ℝ)^(2*p))*(finiteTimeFactor R E N:ℝ) :=
            mul_le_mul timeB (finiteTimeFactor_le (Nat.lt_of_not_ge hN)) (by positivity) (by positivity)
          _ = _ := by push_cast [G]; ring
      have tr : (G:ℝ)*(size i:ℝ)^(2*p) ≤ (J:ℝ)*(size i:ℝ)^e := by
        exact_mod_cast grow i G J _ _ (Nat.le_add_left _ _) (le_max_right _ _)
      have one : 1 ≤ (2:ℝ)^(exponent k K i (δ:ℝ)) :=
        Real.one_le_rpow (by norm_num) (by unfold exponent; positivity)
      refine ⟨t,tB.trans (tr.trans (le_mul_of_one_le_right (by positivity) one)),?_⟩
      unfold Routine.takes at ret ⊢
      exact space_mono ret ((poly_src_le k B q i hw).trans
        (grow i (B*H^q) J' _ _ (Nat.le_add_left _ _) (le_max_right _ _)))

#print axioms t2_both_size_all_of_live
end SharpETH.Ordinary

