import Paper7.AlgebraNativeQuotientDepth

/-! A concrete polynomial in the original source size bounds every
private word under the printed packet-exponent schedule. -/

namespace Paper7.NativePrinted

theorem binary_power {s : ℕ} (positive : 0<s) : 2^(Nat.clog 2 s) ≤ 2*s := by
  by_cases small : s=1
  · subst s;norm_num
  have hs : 1<s := by omega
  have hl := Nat.clog_pos (by decide : 1<(2 : ℕ)) hs
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<(2 : ℕ)) hs
  calc
    _ = 2^((Nat.clog 2 s).pred+1) := congrArg (fun n : ℕ=>(2 : ℕ)^n) (Nat.succ_pred_eq_of_pos hl).symm
    _ = 2^(Nat.clog 2 s).pred*2 := pow_succ _ _
    _ ≤ _ := by omega

theorem binary_log (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by decide : 1<(2 : ℕ))).mpr Nat.lt_two_pow_self.le

end Paper7.NativePrinted

namespace Paper7.NativeShadow

open NativeNetwork NativePackets NativeMesh NativeBudget NativePrinted Finset
attribute [local instance] Classical.propDecidable

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]

namespace Frozen

variable {N : Net A} (G : Frozen S N)

omit [CommRing A] in
theorem magnitude_bounds {s : ℕ} (positive : 0<s) (cap : G.a ≤ Nat.clog 2 s) :
    G.poleBudget ≤ 80*Fintype.card N.E*(s+1) ∧
    ∀t : G.Point,extra (wires G.F.P) t ≤ 80*Fintype.card N.E*(s+1) := by
  let M := wires G.F.P
  have hm : M=Fintype.card N.E := wire_count G.F
  have hheight : height M G.u ≤ 4*M := by
    have h := Nat.div_le_self (3*M+G.u-1) G.u
    have hu : G.u ≤ M := G.u_wires
    unfold height
    omega
  have ha := cap.trans (binary_log s)
  have hp := (Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) cap).trans (binary_power positive)
  have high : 6*height M G.u*2^G.a+4*M*(G.a+1) ≤ 80*M*(s+1) := by
    have a := Nat.mul_le_mul hheight hp
    have b := Nat.mul_le_mul_left M ha
    nlinarith
  constructor
  · exact (NativeRow.budget_le G.u_wires).trans (hm ▸ high)
  · intro t
    have scale : NativeBudget.scale t ≤ 2^G.a := Nat.div_le_self _ _
    have a := Nat.mul_le_mul hheight (scale.trans hp)
    have b := Nat.mul_le_mul_left M ha
    change 8*height M G.u*NativeBudget.scale t+8*M*(G.a+1) ≤ _
    rw [←hm]
    nlinarith

end Frozen

namespace Run

variable {D : Order S A R} {H p : ℕ} {N : Net A}

noncomputable def capped (lim : ℕ) : {p : ℕ}→{N : Net A}→Run D H p N→Prop
  | _,_,.leaf _ _ _ => True
  | _,_,.active _ _ _ G kids => G.a ≤ lim ∧ ∀t j β g,capped lim (kids t j β g)

noncomputable def printed (lam : ℕ) : {p : ℕ}→{N : Net A}→Run D H p N→ℕ→Prop
  | _,_,.leaf _ _ _,_ => True
  | _,_,.active _ _ _ G kids,d =>
      G.a=exponent lam d ∧ G.u=levels lam d ∧ ∀t j β g,printed lam (kids t j β g) (d+1)

theorem printed_capped (T : Run D H p N) (lam d : ℕ) (h : printed lam T d) : capped lam T := by
  induction T generalizing d with
  | leaf => trivial
  | active p N on G kids ih =>
    refine ⟨?_,fun t j β g=>ih t j β g (d+1) (h.2.2 t j β g)⟩
    rw [h.1]
    exact exponent_bound lam d

theorem magnitude_maxima {s : ℕ} (positive : 0<s) (T : Run D H p N)
    (cap : capped (Nat.clog 2 s) T) :
    poleMax T ≤ 80*Fintype.card N.E*(s+1) ∧
    nominalMax T ≤ p+1+quotientDepth T*(80*Fintype.card N.E*(s+1)) := by
  induction T with
  | leaf p N small =>
    exact ⟨Nat.zero_le _,by simp [nominalMax,quotientDepth]⟩
  | active p N on G kids ih =>
    let B := 80*Fintype.card N.E*(s+1)
    let T := Run.active p N on G kids
    let d := quotientDepth T
    have bounds := G.magnitude_bounds positive cap.1
    have childBounds (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :=
      ih t j β g (cap.2 t j β g)
    have childSize (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        80*Fintype.card (G.child D p t j β g).E*(s+1) ≤ B :=
      Nat.mul_le_mul_right (s+1) (Nat.mul_le_mul_left 80 (G.smaller D p t j β g).le)
    have childDepth (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        quotientDepth (kids t j β g)+1 ≤ d := by
      have h := G.le_childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) t j β g
      dsimp [d,T,quotientDepth]
      omega
    have probeBound (t : G.Point) : G.index p t+1 ≤ p+1+B := by
      have h := bounds.2 t
      unfold Frozen.index
      dsimp only [B]
      omega
    have one : 1 ≤ d := by dsimp [d,T,quotientDepth];omega
    have enough : p+1+B ≤ p+1+d*B := by
      have h := Nat.mul_le_mul_right B one
      simpa using Nat.add_le_add_left h (p+1)
    constructor
    · apply max_le bounds.1
      apply G.childrenSup_le
      intro t j β g
      exact (childBounds t j β g).1.trans (childSize t j β g)
    · change max (p+1) (max (univ.sup (fun t=>G.index p t+1))
        (G.childrenSup p (fun t j β g=>nominalMax (kids t j β g)))) ≤ p+1+d*B
      apply max_le (Nat.le_add_right _ _)
      apply max_le
      · apply Finset.sup_le
        intro t _
        exact (probeBound t).trans enough
      · apply G.childrenSup_le
        intro t j β g
        have h := (childBounds t j β g).2
        have prod := Nat.mul_le_mul_left (quotientDepth (kids t j β g)) (childSize t j β g)
        have dep := Nat.mul_le_mul_right B (childDepth t j β g)
        have q := probeBound t
        nlinarith

theorem polynomial_width {s : ℕ} (positive : 0<s) (T : Run D H p N)
    (cap : capped (Nat.clog 2 s) T) :
    workingMax T (p+1) ≤ p+1+(2*Fintype.card N.E+1)*(80*Fintype.card N.E*(s+1)) := by
  obtain ⟨pole,nominal⟩ := magnitude_maxima positive T cap
  have depth := quotientDepth_edges T
  have h := root_width T
  have product := Nat.mul_le_mul (Nat.add_le_add_right depth 1) pole
  have nominalProduct := Nat.mul_le_mul_right (80*Fintype.card N.E*(s+1)) depth
  nlinarith

theorem original_polynomial_width {s C : ℕ} (positive : 0<s) (T : Run D H p N)
    (schedule : printed (Nat.clog 2 s) T 0) (size : Fintype.card N.E ≤ C*s) (prec : p+1 ≤ C*s) :
    workingMax T (p+1) ≤ C*s+(2*C*s+1)*(80*C*s*(s+1)) := by
  have h := polynomial_width positive T (printed_capped T _ _ schedule)
  have bounds : 80*Fintype.card N.E*(s+1) ≤ 80*C*s*(s+1) := by nlinarith
  have prod := Nat.mul_le_mul (show 2*Fintype.card N.E+1 ≤ 2*C*s+1 by nlinarith) bounds
  omega

#print axioms magnitude_maxima
#print axioms original_polynomial_width

end Run
end Paper7.NativeShadow
