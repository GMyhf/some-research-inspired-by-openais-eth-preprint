import Paper7.FinitePrecisionCross
import Paper7.FinitePrecisionUnitCircuit
import Paper7.FinitePrecisionRefinement
import Paper7.ScalarExtensionCompilation

/-! Transfer from an actual successful unit-division run, through a
finite quotient, to a charged division-free shared residue-field circuit.
Only its requested homogeneous component needs to agree formally. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial SharedCircuit DegreeComponent
open DivisionElimination (Output componentCircuit component_polynomial component_cost)

variable {I F : Type*} [Fintype I] [Field F]

omit [Fintype I] in
private theorem translate_zero (A : MvPolynomial I F) : translate (fun _ => 0) A=A := by
  have hh : translate (fun _ : I => (0:F)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [translate]
  exact DFunLike.congr_fun hh A

private theorem multiply_bad_jet (E Y : MvPolynomial I F) (d : ℕ)
    (he : ∀α,order α≤d → coeff α E=0) : homogeneousComponent d (E*Y)=0 := by
  have hd : Polynomial.X^(d+1) ∣ scale E := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    rw [scale_coefficient]
    ext α
    rw [coeff_homogeneousComponent,coeff_zero]
    split_ifs with h
    · apply he
      have ha : order α=k := by simpa only [order,Finsupp.degree_eq_sum] using h
      omega
    · rfl
  rw [← scale_coefficient,map_mul]
  exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hd _) d (Nat.lt_succ_self _)

/-- The explicit geometric circuit accepts equality only through degree d
at the residue origin. Its two inputs are actual old DAG registers. -/
theorem low_jet_component {n : ℕ} (p : Program (ArithGate I F) n) (u v : Fin n)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hjet : ∀α,order α≤d → coeff α (p.formal.values X u-H*p.formal.values X v)=0)
    (hB : eval (fun _ => 0) (p.formal.values X v)≠0) :
    ∃ Q : Output I F, Q.length≤3*n+7+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port)=H := by
  let A := p.formal.values X u
  let B := p.formal.values X v
  let c := (eval (fun _=>0) B)⁻¹
  let G := ∑j∈Finset.range (d+1),(1-C c*B)^j
  refine ⟨componentCircuit (fun _=>0) p u v c d,component_cost ..,?_⟩
  rw [component_polynomial]
  simp only [translate_zero]
  change homogeneousComponent d (C c*A*G)=H
  have hr : homogeneousComponent d (C c*(H*B)*G)=H := by
    simpa only [translate_zero,c,G] using geometric_component (H*B) B H (fun _=>0) d hH rfl hB
  have he := multiply_bad_jet (A-H*B) (C c*G) d hjet
  rw [show C c*A*G = C c*(H*B)*G+(A-H*B)*(C c*G) by ring,map_add,he,add_zero,hr]

/-- At the untranslated residue origin, homogeneity allows division by
the scalar B(0) alone. This uses exactly two additional instructions. -/
theorem low_jet_numerator {n : ℕ} (p : Program (ArithGate I F) n) (u v : Fin n)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hjet : ∀α,order α≤d → coeff α (p.formal.values X u-H*p.formal.values X v)=0)
    (hB : eval (fun _ => 0) (p.formal.values X v)≠0) :
    ∃ Q : Output I F, Q.length=n+2 ∧ homogeneousComponent d (Q.body.formal.values X Q.port)=H := by
  let b := eval (fun _ => 0) (p.formal.values X v)
  let body := Program.push (Program.push p (.constant b⁻¹)) (.mul 0 u.succ)
  refine ⟨⟨n+2,body,0⟩,rfl,?_⟩
  change homogeneousComponent d (C b⁻¹*p.formal.values X u)=H
  have hc := cross_low_jet _ _ H d 0 0 le_rfl hH (by simpa only [Nat.add_zero] using hjet)
  have h0 : homogeneousComponent 0 (p.formal.values X v)=C b := by
    rw [homogeneousComponent_zero,show b=coeff 0 (p.formal.values X v) by
      simp only [b,eval_zero',constantCoeff_eq]]
  rw [Nat.add_zero,h0] at hc
  rw [homogeneousComponent_C_mul,hc,mul_comm H,← mul_assoc,← map_mul,inv_mul_cancel₀ hB,map_one,one_mul]

#print axioms low_jet_numerator

/-- Exact homogeneous output in the binary-gate model, with input and
scalar leaves free as in the convolution compiler. -/
theorem exact_from_unit_component {J : Type} (Q : Output J F) (H : MvPolynomial J F) (d T : ℕ)
    (hc : Q.length≤4*T+3) (he : homogeneousComponent d (Q.body.formal.values X Q.port)=H) :
    ∃c : TreeDescent.Circuit F J Unit, c.gates≤(8*T+6)*(d+1)^2 ∧ c.evalMap C X ()=H := by
  refine ⟨HomogeneousCompilation.extract d Q.body Q.port,?_,?_⟩
  · calc
      _ ≤ 2*Q.length*(d+1)^2 := HomogeneousCompilation.extract_cost .. 
      _ ≤ (8*T+6)*(d+1)^2 := Nat.mul_le_mul_right _ (by omega)
  · rw [HomogeneousCompilation.extract_polynomial,he]

#print axioms exact_from_unit_component

section FiniteQuotient

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

noncomputable abbrev finiteProjection (π : R) (p : ℕ) := Ideal.Quotient.mk (Ideal.span ({π^p} : Set R))

omit [Fintype I] [IsDomain R] in
private theorem unit_den_at_origin (π : R) (p : ℕ) (hp : 0<p) (hπ : IsLocalRing.residue R π=0)
    (B : MvPolynomial I R) (x : I→R) (hx : ∀i,IsLocalRing.residue R (x i)=0)
    (hu : IsUnit (finiteProjection π p (eval x B))) :
    eval (fun _ => 0) (MvPolynomial.map (IsLocalRing.residue R) B)≠0 := by
  let res := IsLocalRing.residue R
  have hJ : Ideal.span ({π^p} : Set R) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_pow,hπ,zero_pow hp.ne']
  have hunit := hu.map (Ideal.Quotient.factor hJ)
  have hres : IsUnit (res (eval x B)) := by simpa only [finiteProjection,Ideal.Quotient.factor_mk,res,
    IsLocalRing.residue_def] using hunit
  have hfun : res ∘ x = fun _ => 0 := funext hx
  rw [eval_map,← hfun,← eval₂_comp]
  exact hres.ne_zero

omit [IsDomain R] [IsLocalRing R] in
private theorem projection_zero (π : R) (p : ℕ) (x : R) : finiteProjection π p x=0 ↔ π^p∣x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Taking a finite word quotient, executing its actual unit-only divides,
selecting one trace by the refined BT test, and producing its arithmetic
residue DAG form one theorem. Every emitted instruction is counted. -/
theorem unit_trace_component {q n : ℕ} {T : Type*} [Fintype T] (hq : 1<q)
    (π : R) (hπ0 : π≠0) (hπ : IsLocalRing.residue R π=0)
    (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d k p : ℕ) (hb : 0<b)
    (hp : b*d+k*d+factorialLoss q (Fintype.card T*d/q^k)+1≤p)
    (tr : T→RationalCircuit.Trace (Fin n) R) (H : MvPolynomial (Fin n) R)
    (hH : (MvPolynomial.map (IsLocalRing.residue R) H).IsHomogeneous d)
    (sel : (Fin n→ℕ)→(Fin n→ℕ)→T)
    (actual : ∀t,∃u v,(∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*d/q^k ∧ sel u v=t)
    (works : ∀u v,(∀i,u i<q^k) → (∑i,v i)≤Fintype.card T*d/q^k →
      let x (i : Fin n) := π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i))
      UnitCircuit.run (finiteProjection π p) (tr (sel u v)) x=some (finiteProjection π p (eval x H))) :
    ∃t u v,(∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*d/q^k ∧ sel u v=t ∧
      ∃ Q : Output (Fin n) (IsLocalRing.ResidueField R), Q.length≤4*(tr t).length+3 ∧
        homogeneousComponent d (Q.body.formal.values X Q.port)=MvPolynomial.map (IsLocalRing.residue R) H := by
  classical
  let φ := finiteProjection π p
  let res := IsLocalRing.residue R
  let E (t : T) := UnitCircuit.num (tr t)-H*UnitCircuit.den (tr t)
  let x (u v : Fin n→ℕ) (i : Fin n) := π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i))
  have hv (u v) (hu : ∀i,u i<q^k) (hval : (∑i,v i)≤Fintype.card T*d/q^k) :
      π^p ∣ eval (x u v) (E (sel u v)) := by
    apply (projection_zero _ _ _).mp
    have he := (UnitCircuit.run_polynomials φ (tr (sel u v)) (x u v) _ (works u v hu hval)).2
    simpa only [E,map_sub,map_mul,sub_eq_zero,φ] using he
  obtain ⟨t,u,v,hu,hve,hselect,ht⟩ := bounded_trace_prefix hq π hπ0 hπ hgen digit h0 hsep b d k p hb hp
    E sel actual (fun u v hu hv' => hv u v hu hv')
  refine ⟨t,u,v,hu,hve,hselect,?_⟩
  have hrun := works u v hu hve
  rw [hselect] at hrun
  have hu' := (UnitCircuit.run_polynomials φ (tr t) (x u v) _ hrun).1
  have hden := unit_den_at_origin π p (by omega) hπ (UnitCircuit.den (tr t)) (x u v)
    (fun i => by simp [x,hπ,zero_pow hb.ne']) hu'
  let Cc := UnitCircuit.compile (tr t).program
  let P := Cc.body.mapConstants res
  let a := Cc.numerator (tr t).output
  let z := Cc.denominator (tr t).output
  have hnum : P.formal.values X a = MvPolynomial.map res (UnitCircuit.num (tr t)) :=
    ScalarExtensionCompilation.formal_map res Cc.body a
  have hdem : P.formal.values X z = MvPolynomial.map res (UnitCircuit.den (tr t)) :=
    ScalarExtensionCompilation.formal_map res Cc.body z
  have hjet (α) (hα : order α≤d) :
      coeff α (P.formal.values X a-MvPolynomial.map res H*P.formal.values X z)=0 := by
    rw [hnum,hdem,← map_mul,← map_sub,coeff_map]
    exact ht α hα
  obtain ⟨Q,hc,hout⟩ := low_jet_numerator P a z (MvPolynomial.map res H) d hH hjet
    (by rw [hdem]; exact hden)
  have hcost := UnitCircuit.compile_cost (tr t).program
  change Q.length = (UnitCircuit.compile (tr t).program).length+2 at hc
  exact ⟨Q,by omega,hout⟩

#print axioms unit_trace_component

end FiniteQuotient
#print axioms low_jet_component

end Paper7.RadixGrid
