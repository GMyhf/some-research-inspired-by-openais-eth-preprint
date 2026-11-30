import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsMeasuredIteration

namespace SharpUpper.Canonical.Loop
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape FiniteControl Paper7.NativeDfsControl

/-- Glue one bounded physical file callback into one fixed machine.
No input-dependent machine selection or external access to trajectory states.
The trajectory is only the logical proof of what the executed callback prints. -/
theorem computes_trajectory {α : Type} (n : α → Nat) (states : α → Nat → Word)
    (positive : ∀ x, 0 < n x)
    {B e : Nat}
    (steps_le : ∀ x, n x ≤ B*((states x 0).length+1)^e)
    (len_le : ∀ x j, j ≤ n x → (states x j).length ≤ B*((states x 0).length+1)^e)
    (callback :
      Computes (fun p : Σ x, Fin (n x) => false::states p.1 p.2.val)
        (fun p => decide (p.2.val+1=n p.1)::states p.1 (p.2.val+1))) :
    Computes (fun x => states x 0) (fun x => states x (n x)) := by
  obtain ⟨D,o,A,d,runs⟩ := callback
  obtain ⟨Z,z,C,c,controller⟩ := bounded D o
  let L : Nat → Nat := fun p => B*(p+1)^e
  let T : Nat → Nat := fun p => A*(L p+2)^d
  let P : Nat → Nat := fun p => C*(L p+1)^c
  have f : PolyBound (fun p => P p+L p*(116*(L p+1)+28*T p) +16*T p) := by
    dsimp [P,L,T]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨S,s,hS⟩ := f
  refine ⟨Z,z,S,s,?_⟩
  intro x
  let p := (states x 0).length
  have size := len_le x
  have loop := controller (n x) (states x) (L p) (T p) (T p) (positive x) size
  have each : ∀ j<n x, ∃ u ≤ T p,
      FileCall.Returns D o (Fields.word (false::states x j))
        (Fields.word (decide (j+1=n x)::states x (j+1))) u (T p) := by
    intro j hj
    obtain ⟨u,hu,run⟩ := runs ⟨x,⟨j,hj⟩⟩
    have l : (false::states x j).length+1 ≤ L p+2 := by
      simp only [List.length_cons]
      have bound := size j (Nat.le_of_lt hj)
      change (states x j).length ≤ L p at bound
      omega
    have cap : A*((false::states x j).length+1)^d≤T p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    exact ⟨u,hu.trans cap,space_mono run cap⟩
  obtain ⟨u,hu,run⟩ := loop each
  have costs : n x*(116*(L p+1)+28*T p) ≤ L p*(116*(L p+1)+28*T p) :=
    Nat.mul_le_mul_right _ (steps_le x)
  have pay : P p+L p*(116*(L p+1)+28*T p)+16*T p ≤ S*(p+1)^s := hS p
  change u ≤ P p + n x*(116*(L p+1)+28*T p) at hu
  refine ⟨u,by change u≤S*(p+1)^s; omega,space_mono run ?_⟩
  change P p+16*T p ≤ S*(p+1)^s
  omega

#print axioms computes_trajectory
end SharpUpper.Canonical.Loop
