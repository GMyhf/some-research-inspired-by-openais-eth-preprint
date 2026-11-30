import Paper7.MainSuppliedMonic

/-! Concrete shared scalarization of the three-axis quotient at its complete
coordinate dimension. A monic modulus may have repeated or reducible factors. -/
namespace Paper7.MainSupplied
open TreeDescent MainReconstruction Polynomial
open scoped Polynomial

variable (f : ℚ[X]) (hm : f.Monic) {n : ℕ} (deg : f.natDegree=n+1) (v z : ℕ)
variable {I O : Type}

noncomputable def threeAxes (P : Circuit (Jet (Jet (AdjoinRoot f) (v+1)) (z+1)) I O) :=
  monicCompile f hm deg (twoAxes (algebraMap ℚ _) v z P)

theorem three_axes_gates (P : Circuit (Jet (Jet (AdjoinRoot f) (v+1)) (z+1)) I O) :
    (threeAxes f hm deg v z P).gates≤48*((n+1)*(v+1)*(z+1))^2*P.gates := by
  apply (monic_gates f hm deg _).trans
  apply (Nat.mul_le_mul_left _ (two_axes_gates _ v z P)).trans_eq
  ring

noncomputable def readThree (w : Jet (Jet (AdjoinRoot f) (v+1)) (z+1))
    (j : Fin (z+1)) (k : Fin (v+1)) (i : Fin (n+1)) :=
  (PermissionCompanionPolynomial.basis f hm deg).repr (readJet _ k (readJet _ j w)) i

theorem three_axes_correct (P : Circuit (Jet (Jet (AdjoinRoot f) (v+1)) (z+1)) I O)
    (x : I→Jet (Jet (AdjoinRoot f) (v+1)) (z+1)) (o : O) (j : Fin (z+1)) (k : Fin (v+1)) (i : Fin (n+1)) :
    (threeAxes f hm deg v z P).evalMap (RingHom.id ℚ)
      (fun t => readThree f hm deg v z (x t.1.1.1) t.1.1.2 t.1.2 t.2) (((o,j),k),i)=
        readThree f hm deg v z (P.evalMap (RingHom.id _) x o) j k i := by
  let inputs (t : (I×Fin (z+1))×Fin (v+1)) := readJet _ t.2 (readJet _ t.1.2 (x t.1.1))
  exact (monic_correct f hm deg (twoAxes (algebraMap ℚ _) v z P) inputs ((o,j),k) i).trans
    (congrArg (fun a => (PermissionCompanionPolynomial.basis f hm deg).repr a i)
      (two_axes_correct (algebraMap ℚ _) v z P x o j k))

end Paper7.MainSupplied
#print axioms Paper7.MainSupplied.three_axes_gates
#print axioms Paper7.MainSupplied.three_axes_correct
