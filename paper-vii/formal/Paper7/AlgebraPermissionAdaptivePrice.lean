import Paper7.AlgebraPermissionAdaptiveWitness
import Paper7.AlgebraPermissionMixedPrice

/-! Price the actual scalar products and mixed-precision outputs on a
single selected transcript. The numerical identities, integrality and
promise correctness need only hold on inputs realizing that transcript. -/

namespace Paper7.PermissionAdaptivePrice

open Finset Filter CopyCuts TwoPrinted RouteBias HeavyWords PhysicalCells
  PermissionSubcubeFactors PermissionBundleFrame PermissionProbeTranscript
  PermissionAdaptiveWitness PermissionMixedBlocks
open scoped Classical BigOperators Topology

variable {N K : ℕ} {Q O T R L F : Type} [Fintype T] [CommRing R] [Field L] [Field F]
  {P : Program (Edge N) K O} {hist : Frame (Edge N) K×O} {root : Fin N}
  {C : Q→Port N K→Bool} {m:Q→ℕ} (w:Choice P hist root C m)

theorem width (q:Q) : m q≤Fintype.card w.kept := by
  exact_mod_cast (w.margin q).trans (dot_bound _ _ _ q)

theorem scalar (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ) (out:(Port N K→Bool)→R)
    (terms:T→Term C L)
    (row:∀x,inspect P blank x=hist → φ (out x)=∑t,work C (terms t) x) :
    (((2:F)=0) → (∀x,inspect P blank x=hist → ψ (out x)=(countCNF root x:F)) →
       1≤∑t,1/(2:ℚ)^m (terms t).atCut) ∧
    ((∀x,inspect P blank x=hist → countCNF root x≤1 → ψ (out x)=(countCNF root x:F)) →
       (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤∑t,1/(2:ℚ)^m (terms t).atCut) := by
  have proof := PermissionSubcubeFactors.original w.cube w.orientation m w.margin root w.models φ ψ inj out terms
    (fun b=>row _ (w.fixed b)) (width w)
  exact ⟨fun two ex=>proof.1 two (fun b=>ex _ (w.fixed b)),
    fun ex=>by simpa only [Fintype.card_coe] using proof.2 (fun b=>ex _ (w.fixed b))⟩

theorem mixed (B:T→Item C) (out:(Port N K→Bool)→ℤ)
    (acceptable : ∀x,inspect P blank x=hist → ∃e:ℤ,∑j,(B j).raw x=(out x:ℚ)+2*e) :
    ((∀x,inspect P blank x=hist → (out x:ZMod 2)=(countCNF root x:ZMod 2)) →
      1≤PermissionMixedPrice.total B m) ∧
    ((∀x,inspect P blank x=hist → countCNF root x≤1 → (out x:ZMod 2)=(countCNF root x:ZMod 2)) →
      (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤PermissionMixedPrice.total B m) := by
  have all_ (x:Port N K→Bool) : ∃ e:ℤ, inspect P blank x=hist → ∑j,(B j).raw x=(out x:ℚ)+2*e := by
    by_cases branch : inspect P blank x=hist
    · obtain ⟨e,h⟩ := acceptable x branch
      exact ⟨e,fun _=>h⟩
    · exact ⟨0,fun h=>(branch h).elim⟩
  choose err eq using all_
  let out' (x:Port N K→Bool) := out x+2*err x
  let φ := Int.castRingHom ℚ
  let ψ := Int.castRingHom (ZMod 2)
  have two : (2:ZMod 2)=0 := by decide
  have exact_ (x:Port N K→Bool) (branch:inspect P blank x=hist) :
      φ (out' x)=∑j,work C (PermissionMixedPrice.terms B j) x := by
    rw [Fintype.sum_sigma]
    simpa [φ,out',Item.raw,PermissionMixedPrice.terms] using (eq x branch).symm
  have res (x:Port N K→Bool) : ψ (out' x)=(out x:ZMod 2) := by simp [ψ,out',two]
  have base := scalar w φ ψ Int.cast_injective out' (PermissionMixedPrice.terms B) exact_
  refine ⟨fun corr=> (base.1 two (fun x br=>(res x).trans (corr x br))).trans (PermissionMixedPrice.price B m),
    fun corr=> (base.2 (fun x br h=>(res x).trans (corr x br h))).trans (PermissionMixedPrice.price B m)⟩

theorem eventual {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] (alphabet:22≤Fintype.card A) :
    ∀ᶠ N:ℕ in atTop, ∀ (u v:ℕ) (root:Fin N) (seed:Pins N→Bool)
      (P:Program (Edge N) (printedK N) (Layouts u v A root seed)),
      (∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*printedK N) →
      (∀x,PermissionAdaptiveQuads.Valid (inspect P blank x).2) →
      ∃z : CycleCompletion.Spanning (Fin N),
        let hist:=online P blank (PermissionPhysicalSecret.law (PermissionPhysicalSecret.physical N) z)
        ∀core:Finset (Fin N),1000*core.card≤N →
        ∃U : Fin (u+1)→Finset A, ∃V : Fin (v+1)→Finset (Fin 64),
          Nonempty (Choice P hist root (cut (mainOwner hist.2) (appendixOwner hist.2) U V)
            (fun q=>TwoSchedule.margin (N/20) (RouteBias.width q))) ∧
          ∀q:Coordinates u v,N≤102400000*TwoSchedule.margin (N/20) (RouteBias.width q)*(RouteBias.width q).sqrt := by
  filter_upwards [PermissionQuadSchedule.eventually_room] with N h
  intro u v root seed P reads valid
  exact PermissionAdaptiveWitness.ordinary alphabet h.1 h.2.1 h.2.2 P reads valid

#print axioms width
#print axioms scalar
#print axioms mixed
#print axioms eventual
end Paper7.PermissionAdaptivePrice
