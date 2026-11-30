import Paper7.AlgebraPermissionSparseOrdering
import Paper7.AlgebraPermissionSparseRadix

/-! On one actual leaf every legalized Newton term is coefficientwise
divisible after the affine change of its scalar parameter. A center outside
a short leaf contributes its full scalar factor; a matching center forces
full depth and then contributes the whole requested modulus. -/
namespace Paper7.SparseBall
open Finset Polynomial SparseOrdering SparseTrie SparseRadix
variable {R D S:Type} [CommRing R] [IsDomain R] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype D] [DecidableEq D] {π:R} (sys:Digits π D) (allDiv:∀x y:R,x∣y ∨ y∣x) (z:S→R)

noncomputable def anchor (j:ℕ):S:=best allDiv z (factor allDiv z j)
noncomputable def marks (n:ℕ):Finset S:=(range n).image (anchor allDiv z)
omit [IsDomain R] in
theorem mark_count (n:ℕ):(marks allDiv z n).card≤n:=card_image_le.trans_eq (card_range n)

noncomputable def path (a n:ℕ) (s:S):List D:=route (digit sys z) a 0 (marks allDiv z n) s
noncomputable def affinity (π center:R) (l:ℕ):R[X]:=C center+C (π^l)*X

omit [Fintype D] in
theorem alternatives (nz:π≠0) {a b n:ℕ} (budget:b≤a) (s:S) {j:ℕ} (hj:j<n):
    let l:=(path sys allDiv z a n s).length
    (z s-node allDiv z j)∣π^l ∨ (π^b∣z s-node allDiv z j ∧ π^b∣π^l):=by
  let M:=marks allDiv z n
  let e:=anchor allDiv z j
  have he:e∈M:=mem_image_of_mem _ (mem_range.mpr hj)
  let w:=path sys allDiv z a n s
  have seen:Agrees (digit sys z) s 0 w:=agrees _ _ _ _ _
  change (z s-z e)∣π^w.length ∨ _
  rcases allDiv (z s-z e) (π^w.length) with h|h
  · exact Or.inl h
  · have shared:Agrees (digit sys z) e 0 w:=(path_congruence sys nz z s e w 0 seen).mpr h
    have eq_:w.length=a:=marked _ a 0 M s e he shared
    exact Or.inr ⟨(pow_dvd_pow π (budget.trans_eq eq_.symm)).trans h,pow_dvd_pow π (budget.trans_eq eq_.symm)⟩

omit [IsDomain R] in
private theorem affine_factor (center t v:R) (M:R) (h:(center-t)∣v ∨ (M∣center-t∧M∣v)):
    C (center-t)∣(C center+C v*X-C t) ∨ C M∣(C center+C v*X-C t):=by
  have eq_:C center+C v*X-C t=C (center-t)+C v*X:=by rw [map_sub];ring
  rw [eq_]
  rcases h with h|⟨h₁,h₂⟩
  · exact Or.inl (dvd_add dvd_rfl ((map_dvd C h).mul_right _))
  · exact Or.inr (dvd_add (map_dvd C h₁) ((map_dvd C h₂).mul_right _))

omit [Fintype D] in
theorem product_content (nz:π≠0) {a b n:ℕ} (budget:b≤a) (s:S) (j:ℕ) (hj:j≤n):
    let A:=affinity π (z s) (path sys allDiv z a n s).length
    C ((factor allDiv z j).eval (z s))∣(factor allDiv z j).comp A ∨ C (π^b)∣(factor allDiv z j).comp A:=by
  dsimp only
  induction j with
  | zero=>simp [factor]
  | succ j ih=>
    let A:=affinity π (z s) (path sys allDiv z a n s).length
    have h:=affine_factor (z s) (node allDiv z j) (π^(path sys allDiv z a n s).length) (π^b)
      (alternatives sys allDiv z nz budget s (by omega:j<n))
    change _∣(factor allDiv z j*(X-C (node allDiv z j))).comp A ∨ _∣(factor allDiv z j*(X-C (node allDiv z j))).comp A
    change C ((factor allDiv z j*(X-C (node allDiv z j))).eval _)∣_ ∨ _
    simp only [eval_mul,eval_sub,eval_X,eval_C,map_mul,mul_comp,sub_comp,X_comp,C_comp]
    rcases ih (by omega) with old|full
    · rcases h with local_|full
      · exact Or.inl (mul_dvd_mul old local_)
      · exact Or.inr (dvd_mul_of_dvd_right full _)
    · exact Or.inr (full.mul_right _)

omit [Fintype D] in
theorem content (nz:π≠0) {a b n:ℕ} (budget:b≤a) (P:R[X]) (low:P.natDegree<n)
    (law:∀i,π^b∣P.eval (z i)) (s:S):
    C (π^b)∣P.comp (affinity π (z s) (path sys allDiv z a n s).length):=by
  let A:=affinity π (z s) (path sys allDiv z a n s).length
  have ex:=congrArg (fun T:R[X]=>T.comp A) (SparseOrdering.exact allDiv z P low)
  dsimp only at ex
  change _∣P.comp A
  rw [←ex,Polynomial.sum_comp]
  apply dvd_sum;intro j hj
  simp only [mul_comp,C_comp]
  have law_ :=(laws allDiv z P (π^b) law j).2 s
  rcases product_content sys allDiv z nz budget s j ((mem_range.mp hj).le) with h|h
  · have hsub:=map_dvd C law_
    rw [map_mul] at hsub
    exact hsub.trans (mul_dvd_mul h dvd_rfl)
  · exact h.mul_right _

#print axioms alternatives
#print axioms product_content
#print axioms content
end Paper7.SparseBall
