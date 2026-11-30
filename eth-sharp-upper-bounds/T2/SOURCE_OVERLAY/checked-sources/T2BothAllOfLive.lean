import T2MachineShellWithDensity
import T2ClauseRate
import SharpFlowerOuterRate
import T2FinishCharge
import T2FixedRoute
import SharpFlowerSmallClauseBound

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open ETHSharpOuter.SparseDfs.Flower

/-- Conditional quantitative closure on every canonical input, including
the finite exceptional range. The same ordinary machine is selected before its
canonical input. Only the explicitly specified live leaf solver and its
sharp numerical clock/space remain as assumptions. -/
theorem t2_both_all_of_live (k : Nat) (hk : 2 ≤ k) (D : Decider) (d : Fin D.k)
    (DT DW : Nat → Nat) (law : LeafRenderer.senderLeafLaw k D d DT DW)
    (c : ℝ) (hc : 0 ≤ c) (a s b w : Nat)
    (liveT : ∀ n≥20, (DT n:ℝ) ≤ (a:ℝ)*((n:ℝ)+1)^s*(2:ℝ)^(c*generalScale n))
    (liveW : ∀ n≥20, DW n ≤ b*(n+1)^w) :
    ∃ Z : Routine,
      (∃ A p B q : Nat, ∃ R E₀ : ℝ, 0 ≤ R ∧ 0 ≤ E₀ ∧
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
          ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*(((src i).length+1:ℕ):ℝ)^p*(2:ℝ)^(E₀+R*max 0 (generalScale i.n)) ∧
            Z.takes (src i) (out i) t (B*((src i).length+1)^q)) ∧
      (∀ ρ : Nat, ∃ A p B q K : Nat,
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
          2^(2^ρ) ≤ i.n → i.rows.length ≤ ρ*i.n →
          ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*(((src i).length+1:ℕ):ℝ)^p*(2:ℝ)^(exponent k K i (ρ:ℝ)) ∧
            Z.takes (src i) (out i) t (B*((src i).length+1)^q)) := by
  obtain ⟨Z,H,h,G,g,B0,b0,C,e,K,P,run⟩ :=
    t2_machine_shell_with_density k hk D d DT DW law
  obtain ⟨F,f,V,v,outer⟩ := CanonicalIngress.outer_rate_of_live k P DT DW c hc a s b w liveT liveW
  let S := max h (max g (max b0 (max f e)))
  let U := max h (max g (max b0 (max v e)))
  let A := H+1+G+B0*2^b0+F+C
  let B := H+G+B0*2^b0+V+C
  let C1 : ℝ := (K:ℝ)*Real.sqrt (1+Real.logb 2 (8*max 1 (k:ℝ)))*(64*(k:ℝ)+11)
  let R := max C1 (c+1)
  let E₀ := smallClauseExponent k K
  have e0 : 0 ≤ E₀ := small_clause_exponent_nonneg _ _
  have r0 : 0 ≤ R := (by linarith : 0 ≤ c+1).trans (le_max_right _ _)
  refine ⟨Z, ?_, ?_⟩
  · refine ⟨A,S,B,U,R,E₀,r0,e0,?_⟩
    intro i canon wide
    let L := (src i).length+1
    let z := CanonicalIngress.asSourceDomain k i wide
    let plen := (CanonicalIngress.sourceCount z).length
    let E := E₀+R*max 0 (generalScale i.n)
    have ex0 : 0 ≤ E := add_nonneg e0 (mul_nonneg r0 (le_max_left _ _))
    have extend (x : ℝ) (hx : x ≤ R*generalScale i.n) : x ≤ E :=
      hx.trans <| (mul_le_mul_of_nonneg_left (le_max_right _ _) r0).trans
        (le_add_of_nonneg_left e0)
    have hL : 1 ≤ L := by dsimp [L]; omega
    have hsize : size i ≤ L := by
      have hlen := SharpUpper.Canonical.source_length_exact i.n i.rows
      change i.n+i.rows.length+1 ≤ (SharpUpper.Canonical.source i.n i.rows).length+1
      omega
    have plenLe : plen ≤ L := by
      have eq : plen=i.n+1 := by
        dsimp only [plen,z]
        rw [CanonicalIngress.fixed_source_count_word]
        exact Paper7.NativeDfsLeaf.MaskFile.size _ _
      rw [eq]
      exact CanonicalIngress.bitBudget_declared i.n i.rows
    have monoN (M x Y y : Nat) (hm : M ≤ Y) (hx : x ≤ y) :
        M*L^x ≤ Y*L^y := Nat.mul_le_mul hm (Nat.pow_le_pow_right hL hx)
    have hAr (M x : Nat) (hm : M ≤ A) (hx : x ≤ S) :
        (M:ℝ)*(L:ℝ)^x ≤ (A:ℝ)*(L:ℝ)^S := by
      exact_mod_cast monoN M x A S hm hx
    have nonneg : 0 ≤ clauseCap i := by unfold clauseCap; split <;> positivity
    obtain ⟨t,u,clock,extra,done_⟩ := run i canon wide (clauseCap i) nonneg (chosen_clause_cap i)
    cases hs : totalSparse i.n i.rows.length with
    | true =>
      try simp only [hs,if_true] at clock done_
      have hex : exponent k K i (clauseCap i) ≤ E := by
        by_cases hn : 20 ≤ i.n
        · exact extend _ ((clause_cap_general_exponent k K i hn).trans
            (mul_le_mul_of_nonneg_right (le_max_left C1 (c+1))
              (CanonicalIngress.generalScale_nonneg hn)))
        · exact (clause_cap_small_exponent k K i (by omega)).trans
            (le_add_of_nonneg_right (mul_nonneg r0 (le_max_left _ _)))
      have tL : (t:ℝ) ≤ (C:ℝ)*(L:ℝ)^e*(2:ℝ)^E := by
        have hp : ((C*size i^e:ℕ):ℝ) ≤ (C:ℝ)*(L:ℝ)^e := by
          exact_mod_cast Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsize e)
        exact clock.trans (mul_le_mul hp (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex)
          (by positivity) (by positivity))
      have wL : C*size i^e ≤ C*L^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      have plus : u ≤ H*L^h+1+G*L^g+0*(L+0)^0+t := by simpa only [Nat.zero_mul, Nat.add_zero] using extra
      obtain ⟨tb,wb⟩ := t2_finish_charge H h G g 0 0 C e C e L 0 t u (C*size i^e)
        (Nat.zero_le _) hL E ex0 plus tL wL
      refine ⟨u,?_,?_⟩
      · exact tb.trans (mul_le_mul_of_nonneg_right (hAr _ _ (by dsimp [A];omega) (by dsimp [S];omega)) (by positivity))
      · unfold Routine.takes at done_ ⊢
        exact space_mono done_ ((by simpa only [Nat.zero_mul,Nat.zero_add] using wb :
          max (H*L^h) (G*L^g+(C*size i^e)) ≤ (H+G+0*2^0+C)*L^(max h (max g (max 0 e)))).trans
            (monoN _ _ _ _ (by dsimp [B];omega) (by dsimp [U];omega)))
    | false =>
      have hn : 20 ≤ i.n := by
        by_contra h
        have hs' : i.n < 20 := by omega
        simp [totalSparse, hs'] at hs
      have hn0 := CanonicalIngress.generalScale_nonneg hn
      simp [hs] at clock done_
      let T := P.eval L+walkCap k (CanonicalIngress.bare (i.n,i.rows))*(P.eval L+28*DT i.n)
      let W := P.eval L+28*DW i.n
      obtain ⟨ct,cw⟩ := outer i.n i.rows hn
      have tr : (T:ℝ) ≤ (F:ℝ)*(L:ℝ)^f*(2:ℝ)^E := by
        exact ct.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (extend _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0))) (by positivity))
      have hstep : u ≤ H*L^h+1+G*L^g+B0*(L+plen)^b0+T := by
        change t ≤ B0*(L+plen)^b0+T at clock
        change u ≤ H*L^h+1+G*L^g+t at extra
        simpa only [Nat.add_assoc] using (extra.trans (Nat.add_le_add_left clock (H*L^h+1+G*L^g)))
      obtain ⟨tb,wb⟩ := t2_finish_charge H h G g B0 b0 F f V v L plen T u W plenLe hL E ex0 hstep tr cw
      refine ⟨u,?_,?_⟩
      · exact tb.trans (mul_le_mul_of_nonneg_right (hAr _ _ (by dsimp [A];omega) (by dsimp [S];omega)) (by positivity))
      · unfold Routine.takes at done_ ⊢
        exact space_mono done_ (wb.trans (monoN _ _ _ _ (by dsimp [B];omega) (by dsimp [U];omega)))
  · intro ρ
    refine ⟨H+1+G+C, max h (max g (max 0 e)), H+G+C, max h (max g (max 0 e)), K, ?_⟩
    intro i canon wide hlarge hrows
    let L := (src i).length+1
    have hL : 1 ≤ L := by dsimp [L]; omega
    have tag : totalSparse i.n i.rows.length = true :=
      totalSparse_large_fixed ρ i.n i.rows.length hlarge hrows
    have rawCard : i.F.card ≤ i.rows.length := by
      have full := SharpETH.Fixed.CodeNormalization.ordered_complete i.exactRows
      classical
      have e' : (SharpETH.Fixed.CodeNormalization.orderedClauses i.exactRows).toFinset = Finset.univ := by
        ext v'
        simp [full]
      have card : i.F.card ≤ (SharpETH.Fixed.CodeNormalization.orderedClauses i.exactRows).length := by
        rw [← Fintype.card_coe, ← Finset.card_univ, ← e']
        exact List.toFinset_card_le _
      simpa [SharpETH.Fixed.CodeNormalization.orderedClauses] using card
    have fit (_h : totalSparse i.n i.rows.length = true) (_h' : easyRows i.rows = false) :
        (i.F.card:ℝ) ≤ (ρ:ℝ)*i.n := by exact_mod_cast rawCard.trans hrows
    obtain ⟨t,u,clock,extra,done_⟩ := run i canon wide (ρ:ℝ) (by positivity) fit
    simp only [tag, if_true] at clock done_
    let E := exponent k K i (ρ:ℝ)
    have ex0 : 0 ≤ E := by dsimp [E,exponent]; positivity
    have hsize : size i ≤ L := by
      have hl := SharpUpper.Canonical.source_length_exact i.n i.rows
      change i.n+i.rows.length+1 ≤ (SharpUpper.Canonical.source i.n i.rows).length+1
      omega
    have wL : C*size i^e ≤ C*L^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    have tL : (t:ℝ) ≤ (C:ℝ)*(L:ℝ)^e*(2:ℝ)^E := by
      have hp : ((C*size i^e:ℕ):ℝ) ≤ (C:ℝ)*(L:ℝ)^e := by exact_mod_cast wL
      exact clock.trans (mul_le_mul_of_nonneg_right hp (by positivity))
    have plus : u ≤ H*L^h+1+G*L^g+0*(L+0)^0+t := by
      simpa only [Nat.zero_mul,Nat.add_zero] using extra
    obtain ⟨tb,wb⟩ := t2_finish_charge H h G g 0 0 C e C e L 0 t u (C*size i^e)
        (Nat.zero_le _) hL E ex0 plus tL wL
    refine ⟨u,?_,?_⟩
    · simpa only [Nat.zero_mul,Nat.add_zero] using tb
    · unfold Routine.takes at done_ ⊢
      exact space_mono done_ (by simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using wb)

#print axioms t2_both_all_of_live
end SharpETH.Ordinary




