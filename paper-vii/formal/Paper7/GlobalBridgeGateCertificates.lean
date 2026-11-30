import Paper7.GlobalBridgeCertificates
import Paper7.GlobalBridgePrograms

/-! Every failed budget has one nonzero integer certificate per real
finite binary gate topology. Both their individual valuations and the
maximum across possibly different parameter dimensions bound the
precision of every real modular solution. -/
noncomputable section
namespace Paper7.GlobalBridge.GateCertificates
open NativeTopology BalancedFactors SharedCircuit MvPolynomial Integral Certificates Programs
open scoped Classical BigOperators

abbrev Exact {J R:Type} [CommRing R] {m n:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ)
    (p:Program (Node (Bare m R)) n) (o:Ref (Bare m R) n):Prop:=∀j,coeff (u j) (actual p o)=(z j:R)

def empty {J:Type} {m:ℕ} (s:ℕ) (u:J→Fin m→₀ℕ) (z:J→ℤ):Prop:=
  ∀n≤s,∀(p:Program (Node (Bare m (AlgebraicClosure ℚ))) n) (o:Ref (Bare m (AlgebraicClosure ℚ)) n),¬Exact u z p o

theorem unsolved {J:Type} {m s:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (no:empty s u z) (g:Shapes m s):
    ¬∃y:Slot g.1.val→AlgebraicClosure ℚ,Solves (equations g u z) y:=by
  rintro ⟨y,hy⟩
  apply no g.1.val (by have:=g.1.isLt;omega) (instantiate g.2 y).1 (instantiate g.2 y).2
  have eq:actual (instantiate g.2 y).1 (instantiate g.2 y).2=polynomial g.2 y:=instantiate_run _ _ X C
  intro j;rw [eq];exact (solved g u z y).mp hy j

def layout {m s n:ℕ} {R:Type} [CommRing R] (limit:n≤s)
    (p:Program (Node (Bare m R)) n) (o:Ref (Bare m R) n):Shapes m s:=⟨⟨n,by omega⟩,shapeOf p o⟩

theorem budget {J:Type} [Fintype J] {m s:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (no:empty s u z):
    ∃(a:Shapes m s→ℤ) (G:(g:Shapes m s)→J→MvPolynomial (Slot g.1.val) ℤ),
      (∀g,a g≠0 ∧ C (a g)=∑j,G g j*equations g u z j) ∧
      (∀(q n:ℕ) (limit:n≤s) (p:Program (Node (Bare m (ZMod q))) n) (o:Ref (Bare m (ZMod q)) n),
        Exact u z p o→(q:ℤ)∣a (layout limit p o)):=by
  choose a G ne cert using fun g=>finite_identity (equations g u z) (unsolved u z no g)
  refine ⟨a,G,fun g=>⟨ne g,cert g⟩,fun q n limit p o ok=>?_⟩
  let g:=layout limit p o
  have mem:C (a g)∈ideal (equations g u z):=by
    rw [cert g];apply Ideal.sum_mem _;intro j _;exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
  apply divides (equations g u z) (a g) mem q (paramsOf p o)
  apply (solved g u z _).mpr
  have eq:polynomial g.2 (paramsOf p o)=actual p o:=freeze p o X C
  intro j;rw [eq];exact ok j

theorem thresholds {J:Type} [Fintype J] {m s:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (no:empty s u z):
    ∃(a:Shapes m s→ℤ) (A:ℤ) (K:ℕ), A≠0 ∧
      (∀(q n:ℕ) (limit:n≤s) (p:Program (Node (Bare m (ZMod q))) n) (o:Ref (Bare m (ZMod q)) n),
        Exact u z p o→(q:ℤ)∣a (layout limit p o) ∧ (q:ℤ)∣A) ∧
      (∀(k n:ℕ) (limit:n≤s) (p:Program (Node (Bare m (ZMod (2^k)))) n) (o:Ref (Bare m (ZMod (2^k))) n),
        Exact u z p o→k≤padicValInt 2 (a (layout limit p o)) ∧ padicValInt 2 (a (layout limit p o))≤K):=by
  classical
  letI:=Fintype.ofFinite (Shapes m s)
  obtain ⟨a,G,cert,divisor⟩:=budget u z no
  refine ⟨a,∏g,a g,Finset.univ.sup (fun g=>padicValInt 2 (a g)),Finset.prod_ne_zero_iff.mpr (fun g _=>(cert g).1),?_,?_⟩
  · intro q n limit p o ok;have d:=divisor q n limit p o ok
    exact ⟨d,dvd_trans d (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))⟩
  · intro k n limit p o ok;let g:=layout limit p o
    refine ⟨?_,Finset.le_sup (f:=fun t=>padicValInt 2 (a t)) (Finset.mem_univ g)⟩
    apply (padicValNat_dvd_iff_le (p:=2) (Int.natAbs_ne_zero.mpr (cert g).1)).mp
    simpa using Int.natAbs_dvd_natAbs.mpr (divisor (2^k) n limit p o ok)
end Paper7.GlobalBridge.GateCertificates
#print axioms Paper7.GlobalBridge.GateCertificates.budget
#print axioms Paper7.GlobalBridge.GateCertificates.thresholds
