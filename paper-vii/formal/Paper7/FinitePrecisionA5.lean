import Paper7.FinitePrecisionPairCircuit
import Paper7.FinitePrecisionExtension
import Paper7.FinitePrecisionScalarization

/-! End-to-end primitive-denominator transfer with actual shared circuits,
a constructed large enough extension, and a charged return to the residue
field. Infinite residue fields use the original field. -/

namespace Paper7.RadixGrid

open MvPolynomial SharedCircuit TreeDescent

variable {I : Type} {F : Type*} [Field F]

theorem gradedPair_residue [Finite I] {q : ℕ} (hq : 1<q) (digit : Fin q→F)
    (hdigit : Function.Injective digit) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (d s S : ℕ) (hs : s≤S) (H : MvPolynomial I F) (hH : H.IsHomogeneous d)
    (hAB : homogeneousComponent (d+s) (p.formal.values X u)=H*homogeneousComponent s (p.formal.values X v))
    (hB : homogeneousComponent s (p.formal.values X v)≠0) :
    let e := max 1 (Nat.clog q (S+1))
    ∃ Q : Circuit F I Unit, Q.gates≤4*e^3*(10*n*(d+s+1)^2+26+10*(d+1).size) ∧
      homogeneousComponent d (Q.evalMap C X ())=H := by
  classical
  let e := max 1 (Nat.clog q (S+1))
  have he : 0<e := by dsimp [e];omega
  rcases finite_or_infinite F with hf | hf
  · letI : Finite F := hf
    letI := Fintype.ofFinite F
    let E := DigitExtension F e
    letI : Fintype E := Fintype.ofFinite E
    have hqF : q≤Fintype.card F := by simpa using Fintype.card_le_of_injective digit hdigit
    have hlarge : s<Fintype.card E := by
      rw [← Nat.card_eq_fintype_card]
      exact hs.trans_lt (digitExtension_large F hq hqF S)
    obtain ⟨Q,hcost,hres⟩ := gradedPair_extension (algebraMap F E) p u v d s H hH hAB hB hlarge
    obtain ⟨β,j,hj⟩ := one_basis (F := F) (E := E)
    have hr : Module.finrank F E=e := digitExtension_rank F e he
    have hQ := descend_component β (hr.symm ▸ he) j hj Q d H hres
    refine ⟨_,hQ.1.trans ?_,hQ.2⟩
    rw [hr]
    exact Nat.mul_le_mul_left _ hcost
  · letI : Infinite F := hf
    let B := homogeneousComponent s (p.formal.values X v)
    have ha : ∃a : I→F, eval a B≠0 := by
      by_contra! hz
      apply hB
      apply MvPolynomial.funext
      intro x
      simpa [B] using hz x
    obtain ⟨a,ha⟩ := ha
    let c := (eval a B)⁻¹
    have hbound : 0<4*e^3 := by positivity
    refine ⟨_,(geometricPair_cost a p u v d s c).trans ?_,
      geometricPair_component a p u v d s H hH hAB ha⟩
    exact Nat.le_mul_of_pos_left _ hbound

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

theorem primitive_pair_component {n q : ℕ} {T : Type*} [Fintype T]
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
    let e := max 1 (Nat.clog q (S+1))
    ∃t u v,(∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*(d+S)/q^k ∧ sel u v=t ∧
      ∃s≤S, ∃ Q : Circuit (IsLocalRing.ResidueField A) (Fin n) Unit,
        Q.gates≤4*e^3*(10*(P t).length*(d+s+1)^2+26+10*(d+1).size) ∧
          homogeneousComponent d (Q.evalMap C X ())=MvPolynomial.map (IsLocalRing.residue A) H := by
  classical
  obtain ⟨t,u,v,hu,hv,ht,s,hs,hB,hAB⟩ := primitive_pair_selected (K := K) hq π hπ digit h0 hsep
    b d S k p l hb hp P H hom primitive sel active works
  refine ⟨t,u,v,hu,hv,ht,s,hs,?_⟩
  apply gradedPair_residue hq (fun i=>IsLocalRing.residue A (digit i)) hsep
    ((P t).body.mapConstants (IsLocalRing.residue A)) (P t).u (P t).v d s S hs _ hom
  · simpa only [ScalarExtensionCompilation.formal_map,IntegralPair.num,IntegralPair.den] using hAB
  · simpa only [ScalarExtensionCompilation.formal_map,IntegralPair.den] using hB

#print axioms gradedPair_residue
#print axioms primitive_pair_component

end Paper7.RadixGrid
