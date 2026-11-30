import Paper7.FinitePrecisionDenseTrace
import Paper7.FinitePrecisionBinaryDensity

/-! The actual one/two directions factor on all individual Boolean ports.
They have the same slot contrasts as the ordinary-color directions after
reduction modulo two, including the two incompatible special colors. -/
noncomputable section
namespace Paper7.DenseBinaryContrast
open TreeDescent FinitePrecision ProductContraction MvPolynomial BinaryDensity
open scoped BigOperators
variable {E L U A J : Type} [Fintype E] [Fintype L] [Fintype U] [Fintype A]
  [DecidableEq E] [DecidableEq L] [DecidableEq U] [DecidableEq A] [Fintype J] [DecidableEq J] {w : ℕ}

def spread (e : (Bool⊕A) ≃ (Fin w→Bool)) (x : J→Bool⊕A) (j : J×Fin w) := e (x j.1) j.2

omit [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
theorem spread_inj (e : (Bool⊕A)≃(Fin w→Bool)) : Function.Injective (spread (J:=J) e) := by
  intro x y h;funext j;apply e.injective;funext k;exact congrFun h (j,k)

def direction (e : (Bool⊕A) ≃ (Fin w→Bool)) (ρ x : J→Bool⊕A) : ℤ := binary (spread e ρ) (spread e x)

omit [Fintype A] [DecidableEq J] in
theorem parity (e : (Bool⊕A) ≃ (Fin w→Bool)) (ρ x : J→Bool⊕A) :
    (direction e ρ x : ZMod 2)=pin (ZMod 2) ρ x := by
  simp only [direction,Int.cast_natCast,binary_pin,pin,(spread_inj e).eq_iff]

omit [Fintype A] [DecidableEq A] in
theorem canonical (e : (Bool⊕A) ≃ (Fin w→Bool)) (ρ : J→Bool⊕A) (p b : ℕ) (h : b+w*Fintype.card J<p) :
    CreatedFactors.Valid b (witness p b (spread e ρ)) ∧
    (∀x,witness p b (spread e ρ) x≠0) ∧
    ∀x : J→Bool⊕A,((witness p b (spread e ρ) (spread e x)).val:ℤ)=2^b*direction e ρ x := by
  have cap : b+Fintype.card (J×Fin w)<p := by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm w] using h
  exact ⟨(witness_valid _ cap).1,(witness_valid _ cap).2,fun x=>by rw [witness_val _ _ cap];simp [direction]⟩

def input (e : (Bool⊕A) ≃ (Fin w→Bool)) (l : E→L) (u : E→U) (b : ℕ) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (s : (L⊕U)→Bool) (i : RawPair l u (Bool⊕A)) : ℤ :=
  2^b*(if s (blockOf l u i) then
    rawValue l u (fun v=>direction e (ordinary (ρ v))) (fun v=>direction e (ordinary (σ v))) i
    else rawValue l u (fun _=>direction e (special false)) (fun _=>direction e (special true)) i)

def Runs (e : (Bool⊕A) ≃ (Fin w→Bool)) (l : E→L) (u : E→U) (p b : ℕ) (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) : Prop :=
  ∀ (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) (s : (L⊕U)→Bool),
    let x := input e l u b ρ σ s
    let φ := Int.castRingHom (Word p)
    UnitCircuit.run φ t x=some (φ (eval x (graphForm ℤ l u)))

private theorem denominator_at_zero {I : Type} (p b : ℕ) (hp : 1≤p) (hb : 0<b)
    (t : RationalCircuit.Trace I ℤ) (x : I→ℤ) (hx : ∀i,(2:ℤ)^b ∣ x i) (y : Word p)
    (run : UnitCircuit.run (Int.castRingHom (Word p)) t x=some y) :
    eval 0 (MvPolynomial.map (Int.castRingHom (ZMod 2)) (UnitCircuit.den t))=1 := by
  let φ := Int.castRingHom (Word p)
  let f := Int.castRingHom (ZMod 2)
  let red := ZMod.castHom (show 2∣2^p from (by simpa only [pow_one] using pow_dvd_pow (2:ℕ) hp)) (ZMod 2)
  have hmap : red.comp φ=f := Subsingleton.elim _ _
  have ho : IsUnit (f (eval x (UnitCircuit.den t))) := by
    rw [←hmap];exact (UnitCircuit.run_polynomials φ t x y run).1.map red
  have h2 : (2:ZMod 2)=0 := by decide
  have he : f.comp (eval x)=(eval (0 : I→ZMod 2)).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp
    · intro i
      obtain ⟨k,hk⟩ := hx i
      simp [hk,h2,hb.ne']
  have hh : f (eval x (UnitCircuit.den t))=eval 0 (MvPolynomial.map f (UnitCircuit.den t)) :=
    DFunLike.congr_fun he _
  change eval 0 (MvPolynomial.map f (UnitCircuit.den t))=1
  rw [←hh]
  exact (show ∀z : ZMod 2,z≠0→z=1 by decide) _ ho.ne_zero

theorem contrast (e : (Bool⊕A) ≃ (Fin w→Bool)) (l : E→L) (u : E→U) (b p : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p) (hl : ∀v,Nonempty (Ports l v))
    (hu : ∀v,Nonempty (Ports u v)) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (P V : MvPolynomial (RawPair l u (Bool⊕A)) ℤ)
    (tests : ∀ z : (L⊕U)→Bool,
      let base := rawValue l u (fun _=>direction e (special false)) (fun _=>direction e (special true))
      let alt := rawValue l u (fun v=>direction e (ordinary (ρ v))) (fun v=>direction e (ordinary (σ v)))
      let dir := fun i=>(2:ℤ)^b*(if z (blockOf l u i) then alt i else base i)
      (2:ℤ)^p∣eval dir P-eval dir (graphForm ℤ l u*V)) :
    let φ := Int.castRingHom (ZMod 2)
    let T := rawValue l u (fun v=>contrastTable (R:=ZMod 2) false (ρ v)) (fun v=>contrastTable true (σ v))
    slotValue (blockOf l u) T (MvPolynomial.map φ P)=
      (if assignment l ρ=assignment u σ then 1 else 0)*eval 0 (MvPolynomial.map φ V) := by
  let φ := Int.castRingHom (ZMod 2)
  have he := graph_contrast l u b p hb hp (fun _=>direction e (special false)) (fun v=>direction e (ordinary (ρ v)))
    (fun _=>direction e (special true)) (fun v=>direction e (ordinary (σ v))) P V tests
  dsimp only
  rw [←contrast_partition (R:=ZMod 2) l u ρ σ hl hu]
  simpa only [Int.coe_castRingHom,Int.cast_sub,parity,contrastTable] using he


theorem coefficients (e : (Bool⊕A) ≃ (Fin w→Bool)) (l : E→L) (u : E→U) (b p : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p)
    (hl : ∀v,Nonempty (Ports l v)) (hu : ∀v,Nonempty (Ports u v))
    (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) (ok : Runs e l u p b t)
    (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) :
    coeff ((allBlocks (L⊕U)).embDomain (chosen l u ρ σ)) ((extractCircuit l u t).evalMap C X ())=
      if assignment l ρ=assignment u σ then 1 else 0 := by
  let φ := Int.castRingHom (Word p)
  let f := Int.castRingHom (ZMod 2)
  let Z : MvPolynomial (RawPair l u (Bool⊕A)) ℤ := graphForm ℤ l u
  let P := UnitCircuit.num t
  let V := UnitCircuit.den t
  let sample := input e l u b ρ σ
  have hc (s : (L⊕U)→Bool) : (2:ℤ)^p∣eval (sample s) P-eval (sample s) (Z*V) := by
    have hn := (UnitCircuit.run_polynomials φ t (sample s) (φ (eval (sample s) Z)) (ok ρ σ s)).2
    have hv : φ (eval (sample s) P)=φ (eval (sample s) (Z*V)) := by simpa [P,V] using hn
    have hdiv := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ (2^p)).mp hv).symm
    simpa using hdiv
  have h := contrast e l u b p hb hp hl hu ρ σ P V hc
  have hv := denominator_at_zero p b (by omega) hb t (sample (fun _=>false))
    (fun i=>dvd_mul_right _ _) _ (ok ρ σ (fun _=>false))
  rw [←ordinary_slot_coeff,extractCircuit_polynomial,subst_preserves_directions l u hl hu]
  simpa only [P,V,hv,mul_one] using h


end Paper7.DenseBinaryContrast
#print axioms Paper7.DenseBinaryContrast.canonical
#print axioms Paper7.DenseBinaryContrast.coefficients
