import Paper7.QuadraticVerifierSelectedDegrees

/-! A successful graph certificate justifies the same sample-based
algorithm on the compact coordinates of the original cut. -/

namespace Paper7.QuadraticVerifier.SelectedDegrees
open SharedCircuit TruthCNF Selected SelectedIndex
variable {I : Type} {n d w : ℕ}

theorem equation_rep (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool)
    (x : X d→I→Bool) (z : X d→Sel c→Bool)
    (hx : ∀ i,AffineRep (fun y=>x y i))
    (hz : ∀ i,AffineRep (fun y=>z y i)) (ok : valid p c=true) (j : Sel c ⊕ Unit) :
    ∃ q : Poly d,∀ y,Selected.equation p o c (x y) (z y) j=q.eval y := by
  have rep:=representations p c x z hx hz ok
  cases j with
  | inl j=>
    obtain ⟨a,ha⟩:=hz j
    obtain ⟨q,hq⟩:=(rep j.val).2.2
    refine ⟨combine 0 1 1 (lift a) q,?_⟩
    intro y
    change GateRows.bit (z y j)+GateRows.bit (expected p (x y) (evaluate p c (x y) (z y)) j.val)=_
    rw [ha,hq,combine_eval,lift_eval]
    ring
  | inr _=>
    obtain ⟨q,hq⟩:=(rep o).1
    refine ⟨combine 1 1 0 q q,?_⟩
    intro y
    change 1+GateRows.bit (evaluate p c (x y) (z y) o)=_
    rw [hq,combine_eval]
    ring

theorem coordinate_affine (j : Fin d) : AffineRep (fun y : X d=>bitEquiv.symm (y j)) := by
  refine ⟨affine 0 (Pi.single j 1),?_⟩
  intro y
  change bitEquiv (bitEquiv.symm (y j))=_
  rw [Equiv.apply_symm_apply]
  simp [Affine.eval,dot,Pi.single_apply]

theorem certificate (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (ok : valid p c=true) : SelectedCount.Quadratic p o c := by
  intro j
  exact equation_rep p o c (fun y=>((assignment c).symm y).1)
    (fun y=>((assignment c).symm y).2)
    (fun i=>coordinate_affine (input c (.inl i)))
    (fun i=>coordinate_affine (input c (.inr i))) ok ((output c).symm j)

def checkedCount (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool) : Option ℤ :=
  if valid p c then some (SelectedCount.run p o c) else none

theorem checked_exact (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (v : ℤ) (returned : checkedCount p o c=some v) :
    v=(Nat.card {x : Fin w→Bool // p.run (Gate.value x) o=true}:ℤ) := by
  unfold checkedCount at returned
  split_ifs at returned with ok
  · cases returned
    exact SelectedCount.exact p o c (certificate p o c ok)
#print axioms certificate
#print axioms checked_exact
end Paper7.QuadraticVerifier.SelectedDegrees
