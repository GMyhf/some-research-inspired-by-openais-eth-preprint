import Paper7.NativeChoiceDecoder
import Paper7.NativeFrequencySemantics

/-! Finite range scans and frequency scans characterize exactly
one original exponent-compatible choice vector. -/
namespace Paper7.NativeChoiceFrequency
open NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows

 theorem all_range {M:ℕ} (codes:Fin M→ℕ) (bound:ℕ):
    (∀i:Fin M,codes i≤bound) ↔
      (List.range M).all (fun j=>if hj:j<M then decide (codes ⟨j,hj⟩<bound+1) else false)=true:=by
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have small:=List.mem_range.mp hj
    rw [dif_pos small,decide_eq_true_eq]
    exact Nat.lt_succ_of_le (h ⟨j,small⟩)
  · intro h i
    have hit:=h i.val (List.mem_range.mpr i.isLt)
    rw [dif_pos i.isLt,decide_eq_true_eq] at hit
    exact Nat.le_of_lt_succ hit

 theorem flat_codes (R K c:ℕ) (small:c<R*K):
    ∃(r:Fin R) (k:Fin K),c=r.val*K+k.val:=by
  obtain ⟨r,k,eq⟩:=rectangular R K (c+1) (by omega) (by omega)
  refine ⟨r,k,?_⟩
  unfold NativePublicChoice.code at eq
  omega

 theorem rectangle_scan {R K:ℕ} (test:ℕ→Prop) [DecidablePred test]:
    (∀(r:Fin R) (k:Fin K),test (r.val*K+k.val)) ↔
      (List.range (R*K)).all (fun j=>decide (test j))=true:=by
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    obtain ⟨r,k,rfl⟩:=flat_codes R K j (List.mem_range.mp hj)
    exact decide_eq_true (h r k)
  · intro h r k
    have inside:r.val*K+k.val<R*K:=by
      have mul:=Nat.mul_le_mul_right K (show r.val+1≤R by have:=r.isLt;omega)
      rw [Nat.add_mul,Nat.one_mul] at mul
      have:=k.isLt
      omega
    exact of_decide_eq_true (h _ (List.mem_range.mpr inside))

#print axioms all_range
#print axioms rectangle_scan
end Paper7.NativeChoiceFrequency
