import Paper7.FinitePrecisionFractional
import Paper7.FinitePrecisionJetCircuit

/-! A5 with genuine, possibly nonunit numerical denominators. The
cross-multiplied jet, the surviving homogeneous denominator and the exact
graded numerator identity are derived for one actually executed pair. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial SharedCircuit DegreeComponent

variable {I R : Type*} [Fintype I] [CommRing R]

structure IntegralPair (I A : Type*) where
  length : ℕ
  body : Program (ArithGate I A) length
  u : Fin length
  v : Fin length

noncomputable def IntegralPair.num (p : IntegralPair I R) := p.body.formal.values X p.u
noncomputable def IntegralPair.den (p : IntegralPair I R) := p.body.formal.values X p.v

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [IsDiscreteValuationRing A] in
private theorem integral_cross_error (π : A) (p l : ℕ) (u v H : A) (hv : v≠0)
    (hl : π^l ∣ v) (hp : SmallBall.DivAt π p (algebraMap A K u/algebraMap A K v-algebraMap A K H)) :
    π^(p+l) ∣ u-H*v := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨w,hw⟩ := hl
  refine ⟨a*w,?_⟩
  have hkv : algebraMap A K v ≠ 0 := fun hz => hv ((IsFractionRing.injective A K) (hz.trans (map_zero _).symm))
  apply IsFractionRing.injective A K
  calc
    _ = (algebraMap A K u/algebraMap A K v-algebraMap A K H)*algebraMap A K v := by
      simp only [map_sub,map_mul,sub_mul,div_mul_cancel₀ _ hkv]
    _ = _ := by rw [ha,hw]; simp only [map_mul,pow_add];ring

/-- Numerical hypotheses are requirements about the exact fraction at
each actual selected input. They include its nonzero denominator and
optional valuation bonus l. The conclusion provides actual DAGs. -/
theorem primitive_pair_selected {n q : ℕ} {T : Type*} [Fintype T]
    (hq : 1<q) (π : A) (hπ : Irreducible π) (digit : Fin q→A) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue A (digit r)))
    (b d S k p l : ℕ) (hb : 0<b)
    (hp : b*(d+S)+k*(d+S)+factorialLoss q (Fintype.card T*(d+S)/q^k)+1≤p+l)
    (P : T→IntegralPair (Fin n) A) (H : MvPolynomial (Fin n) A)
    (hom : (MvPolynomial.map (IsLocalRing.residue A) H).IsHomogeneous d)
    (primitive : ∀t,∃s≤S,homogeneousComponent s (MvPolynomial.map (IsLocalRing.residue A) (P t).den)≠0)
    (sel : (Fin n→ℕ)→(Fin n→ℕ)→T)
    (active : ∀t,∃u v,(∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*(d+S)/q^k ∧ sel u v=t)
    (works : ∀u v,(∀i,u i<q^k) → (∑i,v i)≤Fintype.card T*(d+S)/q^k →
      let x (i : Fin n) := π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i))
      let t := sel u v
      eval x (P t).den≠0 ∧ π^l∣eval x (P t).den ∧ SmallBall.DivAt π p
        (algebraMap A K (eval x (P t).num)/algebraMap A K (eval x (P t).den)-algebraMap A K (eval x H))) :
    ∃t u v,(∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*(d+S)/q^k ∧ sel u v=t ∧
      ∃s≤S, let red := MvPolynomial.map (IsLocalRing.residue A)
        let B := homogeneousComponent s (red (P t).den)
        B≠0 ∧ homogeneousComponent (d+s) (red (P t).num)=red H*B := by
  classical
  let res := IsLocalRing.residue A
  let E (t : T) := (P t).num-H*(P t).den
  have hz : res π=0 := not_ne_iff.mp (fun hn => hπ.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit π).mp hn))
  obtain ⟨t,u,v,hu,hv,ht,hjet⟩ := bounded_trace_prefix hq π hπ.ne_zero hz (uniformizer_divides π hπ)
    digit h0 hsep b (d+S) k (p+l) hb hp E sel active (by
      intro u v hu hv
      obtain ⟨hn,hl,hc⟩ := works u v hu hv
      simpa only [E,map_sub,map_mul] using integral_cross_error π p l _ _ _ hn hl hc)
  obtain ⟨s,hs,hB⟩ := primitive t
  refine ⟨t,u,v,hu,hv,ht,s,hs,hB,?_⟩
  apply cross_low_jet _ _ _ d s S hs hom
  intro α hα
  simpa only [E,← map_sub,← map_mul,MvPolynomial.coeff_map] using hjet α hα

#print axioms cross_low_jet
#print axioms primitive_pair_selected

end Paper7.RadixGrid
