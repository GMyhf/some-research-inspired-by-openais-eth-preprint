import CertifiedFiberResult

namespace Paper7.DiagonalFrontend.CertifiedFiberTape
open FiberMatchTape

noncomputable def selectorMask (z : Job) : Fin (h z+1)→Bool :=
  mask h (fun a=>a.wanted.val) Job.lower ownerAt z

theorem result_exact (z : Job) (i : Fin (h z+1))
    (match_ : selectorMask z i=true)
    (earlier : ∀ j : Fin (h z+1), j.val < i.val → selectorMask z j=false) :
    first z=i := by
  obtain ⟨hit, least⟩:=first_is_least h (fun a : Job=>a.wanted.val) Job.lower ownerAt z
  have upper : (first z).val ≤ i.val := least i match_
  have lower : i.val ≤ (first z).val := by
    by_cases ok : i.val ≤ (first z).val
    · exact ok
    · have exclusion := earlier (first z) (by omega)
      exact False.elim (Bool.false_ne_true (exclusion.symm.trans hit))
  exact Fin.ext (Nat.le_antisymm upper lower)

theorem wrap (z : Job)
    (miss : ∀ i : Fin (h z+1), i.val < h z → selectorMask z i=false) :
    result z=z.wanted.val := by
  let i := Fin.last (h z)
  have hit : selectorMask z i=true := by
    unfold selectorMask mask
    exact dif_neg (Nat.lt_irrefl _)
  have f := result_exact z i hit miss
  have bad : ¬(first z).val < h z := by
    rw [f]
    exact Nat.lt_irrefl _
  exact dif_neg bad

#print axioms result_exact
#print axioms wrap
end Paper7.DiagonalFrontend.CertifiedFiberTape



