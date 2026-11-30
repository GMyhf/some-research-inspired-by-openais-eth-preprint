import Paper7.NormalBarrierSparseWalshCITransform

/-! Every supported frequency descends through the actual period
quotient. In particular a hidden rank-r representation gives at most
2^r distinct nonzero Walsh coordinates. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices
open scoped Classical

def descend (C : X w→Bool) (f : ↥(TraceSlices.spectrum C)) : Form (dimension C) :=
  let vanishes : periods C≤LinearMap.ker f.val := fun v p=>
    LinearMap.mem_ker.mpr ((period_coords C v).mp p f.val f.property)
  ((periods C).liftQ f.val vanishes).comp (identify C).symm.toLinearMap

theorem descend_at (C : X w→Bool) (f : ↥(TraceSlices.spectrum C)) (v : X w) :
    descend C f (quotient C v)=f.val v := by
  unfold descend quotient
  have h : (identify C).symm (quotient C v)=(periods C).mkQ v := (identify C).symm_apply_apply _
  have kernel : periods C≤LinearMap.ker f.val := fun u p=>LinearMap.mem_ker.mpr ((period_coords C u).mp p f.val f.property)
  change (periods C).liftQ f.val kernel ((identify C).symm (quotient C v))=f.val v
  rw [h];rfl

theorem descend_injective (C : X w→Bool) : Function.Injective (descend C) := by
  intro f g eq
  apply Subtype.ext
  apply LinearMap.ext;intro v
  exact (descend_at C f v).symm.trans ((DFunLike.congr_fun eq (quotient C v)).trans (descend_at C g v))

theorem spectrum_bound (C : X w→Bool) : (TraceSlices.spectrum C).card≤2^dimension C := by
  have bound:=Fintype.card_le_of_injective _ (descend_injective C)
  simpa only [Fintype.card_coe,form_card] using bound

theorem hidden (C : X w→Bool) (L : X w→ₗ[F]X r) (g : X r→Bool) (factor : C=g ∘ L) :
    (support C).card≤2^r := by
  rw [support_card]
  exact (spectrum_bound C).trans (Nat.pow_le_pow_right (by decide) (smallest C L g factor))

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.hidden
