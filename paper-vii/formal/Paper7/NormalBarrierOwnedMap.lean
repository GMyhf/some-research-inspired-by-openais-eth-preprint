import Paper7.NormalBarrierOwnedLocals

/-! The actual private sums and whole contraction commute with the
chosen residue map, before and after weighting the unique owners. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open scoped BigOperators Classical
variable {E S R K : Type*} [Fintype E] [Fintype S] [DecidableEq S]
  [CommRing R] [CommRing K] {w : ℕ}

omit [Fintype E] [Fintype S] in
theorem map_term (φ : R→+*K) (H : Model E S w) (z : Fin w→R) (s : S)
    (ps : Fingerprint.Local H.endpt s) (bs : Fin (H.hidden s)→Bool) :
    φ (term H z s ps bs)=term H (φ ∘ z) s ps bs := by
  simp only [term,map_mul,map_prod,apply_ite,map_one,map_zero,Function.comp_apply]

omit [Fintype E] [Fintype S] in
theorem map_entry (φ : R→+*K) (H : Model E S w) (z : Fin w→R) (s : S)
    (ps : Fingerprint.Local H.endpt s) :
    φ (entry H z s ps)=entry H (φ ∘ z) s ps := by
  simp only [entry,map_sum,map_term]

theorem map_contract (φ : R→+*K) (H : Model E S w) (z : Fin w→R) :
    φ (contract H z)=contract H (φ ∘ z) := by
  simp only [contract,map_sum,map_prod,map_entry]

theorem false_table (H : Model E S w) (s₀ : S) (z : Fin w→R) :
    contract {H with table:=fun _ _ _=>false} z=0 := by
  rw [expanded]
  apply Finset.sum_eq_zero;intro x _
  apply if_neg
  intro yes
  have impossible:=yes s₀
  exact Bool.false_ne_true impossible

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.map_contract
#print axioms Paper7.NormalBarrier.OwnedLocals.false_table
