import Paper7.FinitePrecisionSparseBounds
import Paper7.FinitePrecisionPromisePID

/-! Uniform degree reduction over the odd-localized integers. The
congruence holds on the entire integral domain, so subsequent restriction
to an arbitrary correlated finite message set imposes no box assumption. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu FinitePrecision MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem mapped_eval {A B : Type} [CommRing A] [CommRing B]
    (φ : A→+*B) (P : MvPolynomial I A) (z : I→A) :
    φ (eval z P)=eval (fun i=>φ (z i)) (P.map φ) := by
  rw [eval₂_comp,eval_map]
  rfl

theorem integral_degree (p : ℕ) (P : MvPolynomial I Base) :
    ∃Q : MvPolynomial I Base,Q.totalDegree ≤ Fintype.card I+2*p-2 ∧
      ∀z : I→Base,reduce p (eval z Q)=reduce p (eval z P) := by
  obtain ⟨L,hL⟩ := MvPolynomial.map_surjective (Int.castRingHom (Word p))
    (ZMod.intCast_surjective (n:=2^p)) (P.map (reduce p))
  let last : I→ℕ := fun _=>2^p-1
  let F : ClosedBox last→Unit→Word p := fun x _=>evaluateWord p L x
  have gates : CoordinateGates p F := fun _=>polynomial_wordGate p L
  let Q := sparsePolynomial p (fun k=>F k.val) ()
  refine ⟨Q.map (Int.castRingHom Base),(Finset.sup_mono (MvPolynomial.support_map_subset (Int.castRingHom Base) Q)).trans
    (sparsePolynomial_degree p (fun k=>F k.val) ()),?_⟩
  intro z
  let x : ClosedBox last := fun i=>⟨(reduce p (z i)).val,by
    dsimp [last]
    rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
    exact ZMod.val_lt _⟩
  have point (R : MvPolynomial I ℤ) :
      evaluateWord p R x=eval (fun i=>reduce p (z i)) (R.map (Int.castRingHom (Word p))) := by
    change (Int.castRingHom (Word p)) (eval (fun i=>((x i).val : ℤ)) R)=_
    rw [mapped_eval]
    congr 1
    apply congrArg (fun v : I→Word p=>eval v)
    funext i
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have commute : (reduce p).comp (Int.castRingHom Base)=Int.castRingHom (Word p) :=
    Subsingleton.elim _ _
  calc
    reduce p (eval z (Q.map (Int.castRingHom Base))) =
        eval (fun i=>reduce p (z i)) ((Q.map (Int.castRingHom Base)).map (reduce p)) := mapped_eval ..
    _ = eval (fun i=>reduce p (z i)) (Q.map (Int.castRingHom (Word p))) := by rw [map_map,commute]
    _ = evaluateWord p Q x := (point Q).symm
    _ = evaluateWord p L x := sparsePolynomial_correct gates () x
    _ = eval (fun i=>reduce p (z i)) (L.map (Int.castRingHom (Word p))) := point L
    _ = reduce p (eval z P) := by rw [hL];exact (mapped_eval (reduce p) P z).symm

#print axioms integral_degree

end Paper7.CorrelatedDegree
