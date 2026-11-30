import NativeModePickedSupport

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.NativeModeMetadata (Mode Choices)

/-- The membership test for a chosen occurrence, independent of any rank
coordinate. Both coordinates of the raw incidence are retained. -/
theorem in_source_support_iff_raw (m : Mode) (w : Choices m) (e : Incidence m.a.q) :
    e ∈ toSourceSupport m w ↔
      ∃ c : BlockPos m, rawAt m c = (e.val.1.val,e.val.2) ∧ loadedBit m w c = true := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (originalIncidenceEquiv m).surjective e
    change occurrence m c = e at hc
    refine ⟨c, (occurrence_exact m c).symm.trans (congrArg (fun u : Incidence m.a.q => (u.val.1.val,u.val.2)) hc), ?_⟩
    exact (in_source_support m w c).mp (by rw [hc]; exact h)
  · rintro ⟨c, hc, hb⟩
    have hr := (occurrence_exact m c).trans hc
    have hce : occurrence m c = e :=
      by
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun p : Nat × Fin m.a.q.n => p.1) hr
        · exact congrArg (fun p : Nat × Fin m.a.q.n => p.2) hr
    exact hce ▸ (in_source_support m w c).mpr hb

#print axioms in_source_support_iff_raw
end SharpETH.Compact.NativeSourceCount