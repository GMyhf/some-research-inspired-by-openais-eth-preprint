import T2TannerBasisExact06

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Combine both charged physical source searches and the complete literal
shortening exporter on one machine. The supplied costs are proof-side upper
bounds on actual Calls, not configuration words or choices made by the caller. -/
theorem actual_basis_after_charged_searches (k : Nat)
    (G L : Decider) (g : Fin G.k) (l : Fin L.k)
    (gt gw lt lw : TannerLeaf → Nat)
    (graph : ∀ s : TannerLeaf, ∃ t ≤ gt s,
      FileCall.Returns G g (Fields.word (leafWire s))
        (Fields.word (canonicalWitness k s).graphBytes) t (gw s))
    (local_ : ∀ s : TannerLeaf, ∃ t ≤ lt s,
      FileCall.Returns L l (Fields.word (leafWire s))
        (Fields.word (canonicalWitness k s).localBytes) t (lw s)) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a B b C c V v : Nat, ∀ s : BasisLauncher k,
      let h := canonicalWitness k s.leaf
      let P := A*((leafWire s.leaf).length+h.graphBytes.length+1)^a
      let Q := B*(h.leafGraph.length+h.localBytes.length+1)^b
      let R := C*(s.raw.length+h.raw.length+1)^c
      let S := V*(s.prep.raw.length+1)^v
      ∃ u ≤ R+(P+gt s.leaf+1+(Q+lt s.leaf))+1+S,
        FileCall.Returns Z z (Fields.word s.raw) (Fields.word s.result) u
          (max (R+max (P+gw s.leaf) (Q+lw s.leaf)) S) := by
  obtain ⟨D,d,A,a,B,b,gather⟩ := gather_ranked_witnesses k G L g l
  obtain ⟨Z,z,C,c,V,v,finish⟩ := attach_canonical_basis_launcher k D d
  refine ⟨Z,z,A,a,B,b,C,c,V,v,?_⟩
  intro s h P Q R S
  obtain ⟨gt_,hgt,gRun⟩ := graph s.leaf
  obtain ⟨lt_,hlt,lRun⟩ := local_ s.leaf
  obtain ⟨t,ht,packed⟩ := gather h gt_ (gw s.leaf) lt_ (lw s.leaf) gRun lRun
  have tcap : t ≤ P+gt s.leaf+1+(Q+lt s.leaf) := by
    apply ht.trans
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left hgt P) 1)
      (Nat.add_le_add_left hlt Q)
  obtain ⟨u,hu,done⟩ := finish s t _ packed
  exact ⟨u,hu.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left tcap R) 1) S),
    done⟩

#print axioms actual_basis_after_charged_searches
end SharpETH.GeneralSender.ClauseBank
