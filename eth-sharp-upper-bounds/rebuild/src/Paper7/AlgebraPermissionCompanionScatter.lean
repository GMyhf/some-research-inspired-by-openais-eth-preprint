import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! Copy a table of computed high words into a contiguous low public
array. Earlier entries, source cells and all unrelated bits are preserved. -/
namespace Paper7.PermissionCompanionScatter
open NativeBinary WordSimulation.MultiTape Interpreter Flat
def copy (w u n:ℕ) (src:ℕ→ℕ):List Row:=(List.range n).flatMap (fun i=>copyRows w (src i) (u+w*i))

theorem result (w u n:ℕ) (src:ℕ→ℕ) (m:ℤ→Bool) (separate:∀i,i<n → u+w*n≤src i):
    let m':=rows 0 m (copy w u n src)
    (∀j:ℕ,j<u ∨ u+w*n≤j → m' j=m j) ∧ ∀i,i<n → view m' (u+w*i) w=view m (src i) w:=by
  induction n with
  | zero=>simp [copy,rows]
  | succ n ih=>
    let d:=u+w*n
    let m0:=rows 0 m (copy w u n src)
    have eq:u+w*(n+1)=d+w:=by dsimp [d];ring
    have before:u+w*n≤d+w:=by dsimp only [d];omega
    have past:∀i,i<n → u+w*n≤src i:=fun i hi=>before.trans (eq ▸ separate i (by omega))
    have old:=ih past
    have disj:d+w≤src n:=eq ▸ separate n (by omega)
    have rhs:view m0 (src n) w=view m (src n) w:=by
      apply view_congr;intro j _;exact old.1 _ (.inr (by omega))
    have executed:copy w u (n+1) src=copy w u n src++copyRows w (src n) d:=by
      simp only [copy,List.range_succ,List.flatMap_append,List.flatMap_singleton,d]
    dsimp only;rw [executed,rows_append]
    constructor
    · intro j hj
      have cases_:j<d ∨ d+w≤j:=by dsimp only [d] at *;omega
      exact (copy_other w _ _ j m0 cases_).trans (old.1 _ (by dsimp only [d] at *;omega))
    · intro i hi
      by_cases last:i=n
      · subst i;exact (copy_value w _ d m0 (.inr disj)).trans rhs
      · have lt:i<n:=by omega
        have room:u+w*i+w≤d:=by have h:=Nat.mul_le_mul_left w lt;rw [Nat.mul_succ] at h;dsimp only [d];omega
        apply Eq.trans _ (old.2 i lt)
        apply view_congr;intro j hj;exact copy_other w _ _ _ m0 (.inl (by omega))

#print axioms result
end Paper7.PermissionCompanionScatter
