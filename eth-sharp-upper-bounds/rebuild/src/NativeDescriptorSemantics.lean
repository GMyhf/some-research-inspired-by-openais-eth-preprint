import NativeDescriptorRow

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeIncidenceEnvelope
open NativePhysicalSlots (physical physical_inj ordinal occupied_ordinal)

def Scope.embed (a : Scope) : a.small ↪ Fin a.n :=
  ⟨physical a.keep,physical_inj a.keep⟩

theorem comp_subset (a : Scope) (t : Finset (Fin a.n)) (A : Finset a.small)
    (complete : ∀ j∈t,a.keep j=true) :
    a.compact t⊆A ↔ t⊆A.map a.embed := by
  constructor
  · intro h j hj
    let k := ordinal a.keep j (complete j hj)
    have e : a.embed k=j := occupied_ordinal .. 
    have m : k∈a.compact t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change a.embed k∈t
      rwa [e]⟩
    exact Finset.mem_map.mpr ⟨k,h m,e⟩
  · intro h j hj
    have m : a.embed j∈t := (Finset.mem_filter.mp hj).2
    obtain ⟨k,hk,eq⟩:=Finset.mem_map.mp (h m)
    exact (a.embed.injective eq) ▸ hk

theorem terms_complete (a : Row) (t : Finset (Fin a.n)) (m : t∈a.ts)
    (j : Fin a.n) (h : j∈t) : (keepScope a).keep j=true :=
  decide_eq_true ((scope_mem a.ts j).mpr ⟨t,m,h⟩)

theorem monomial_count (a : Row) (A : Finset (keepScope a).small) :
    monomialCount (a.ts.map (keepScope a).compact) A =
      monomialCount a.ts (A.map (keepScope a).embed) := by
  let q := keepScope a
  have h : ∀t∈a.ts,q.compact t⊆A ↔ t⊆A.map q.embed := by
    intro t mt
    exact comp_subset q t A (terms_complete a t mt)
  have map_count (l : List (Finset (Fin a.n)))
      (e : ∀t∈l,q.compact t⊆A ↔ t⊆A.map q.embed) :
      monomialCount (l.map q.compact) A=monomialCount l (A.map q.embed) := by
    induction l with
    | nil => rfl
    | cons t ls ih =>
      have front := e t List.mem_cons_self
      have rest := ih (fun z hz=>e z (List.mem_cons_of_mem _ hz))
      simp only [monomialCount] at rest
      by_cases w : t⊆A.map q.embed
      · simp [monomialCount,w,front.mpr w,rest]
      · have b : ¬q.compact t⊆A := fun z=>w (front.mp z)
        simp [monomialCount,w,b,rest]
  exact map_count a.ts h

/-- The exact native finite-difference factor after compression. The
    finite subsets stay indexed by the compact order and are lifted
    to the real source row before evaluating that row's term count. -/
theorem jet_factor (a : Row) (A : Finset (keepScope a).small) (p d : Nat) :
    MainDifferences.diff A (fun B =>
      trackJet p d (monomialCount (a.ts.map (keepScope a).compact) B : Int)) =
    MainDifferences.diff A (fun B =>
      trackJet p d (monomialCount a.ts (B.map (keepScope a).embed) : Int)) := by
  simp_rw [monomial_count]

#print axioms jet_factor
#print axioms comp_subset
#print axioms terms_complete
#print axioms monomial_count
end SharpETH.Compact.NativeDescriptorMonomials