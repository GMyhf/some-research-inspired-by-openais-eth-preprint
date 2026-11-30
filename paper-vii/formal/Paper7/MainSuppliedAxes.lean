import Paper7.MainSuppliedAlgebra

/-! Apply shared jet convolution separately to each truncation axis. This
keeps both supplied quotient dimensions and prices each scalar gate. -/
namespace Paper7.MainSupplied

open TreeDescent MainReconstruction Polynomial
open scoped BigOperators Polynomial

def rebase {R S : Type*} (φ : R→S) : {I O : Type} → Circuit R I O → Circuit S I O
  | _,_,.wiring w => .wiring fun i => (w i).map id φ
  | _,_,.gate op a b => .gate op (a.map id φ) (b.map id φ)
  | _,_,.seq p q => .seq (rebase φ p) (rebase φ q)
  | _,_,.par p q => .par (rebase φ p) (rebase φ q)
  | _,_,.bundle qs => .bundle (fun j => rebase φ (qs j))

theorem rebase_gates {R S : Type*} (φ : R→S) {I O : Type} (P : Circuit R I O) :
    (rebase φ P).gates=P.gates := by
  induction P <;> simp [rebase, Circuit.gates, *]

theorem rebase_correct {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R→+*S) (ψ : S→+*T)
    {I O : Type} (P : Circuit R I O) (x : I→T) (o : O) :
    (rebase φ P).evalMap ψ x o=P.evalMap (ψ.comp φ) x o := by
  have wire {I : Type} (v : I→T) (w : Wire R I) : Wire.evalMap ψ v (w.map id φ)=w.evalMap (ψ.comp φ) v := by cases w <;> rfl
  induction P with
  | wiring w => exact wire x (w o)
  | gate op a b => exact congrArg₂ op.eval (wire x a) (wire x b)
  | seq p q hp hq =>
    change (rebase φ q).evalMap ψ ((rebase φ p).evalMap ψ x) o=_
    rw [hq,funext (hp x)]
    rfl
  | par p q hp hq => cases o with
    | inl i => exact hp x i
    | inr i => exact hq x i
  | bundle qs ih => exact ih o x ()

noncomputable def lowerAxis {R I O : Type} [CommRing R] (φ : ℚ→+*R) (d : ℕ)
    (P : Circuit (Jet R (d+1)) I O) :=
  translate (fun z i => readJet (d+1) i z) (fun op => rebase φ (pair d op)) P

theorem axis_correct {R I O : Type} [CommRing R] (φ : ℚ→+*R) (d : ℕ)
    (P : Circuit (Jet R (d+1)) I O) (x : I→Jet R (d+1)) (o : O) (j : Fin (d+1)) :
    (lowerAxis φ d P).evalMap (RingHom.id R) (fun t => readJet _ t.2 (x t.1)) (o,j) =
      readJet _ j (P.evalMap (RingHom.id _) x o) := by
  apply translate_correct (RingHom.id _) (RingHom.id R) (fun z i => readJet _ i z) _ _ (fun _ _ => rfl)
  intro op a b i
  rw [rebase_correct]
  exact pair_correct φ d op a b i

theorem axis_gates {R I O : Type} [CommRing R] (φ : ℚ→+*R) (d : ℕ)
    (P : Circuit (Jet R (d+1)) I O) : (lowerAxis φ d P).gates ≤ 2*(d+1)^2*P.gates := by
  rw [lowerAxis,translate_charge]
  apply charge_bound
  intro op
  rw [rebase_gates]
  exact pair_bound d op

noncomputable def scalars {R : Type} [CommRing R] (φ : ℚ→+*R) (d : ℕ) : ℚ→+*Jet R (d+1) :=
  (takeJet _).comp (C.comp φ)

noncomputable def twoAxes {R I O : Type} [CommRing R] (φ : ℚ→+*R) (v z : ℕ)
    (P : Circuit (Jet (Jet R (v+1)) (z+1)) I O) :=
  lowerAxis φ v (lowerAxis (scalars φ v) z P)

theorem two_axes_gates {R I O : Type} [CommRing R] (φ : ℚ→+*R) (v z : ℕ)
    (P : Circuit (Jet (Jet R (v+1)) (z+1)) I O) :
    (twoAxes φ v z P).gates ≤ 4*((v+1)*(z+1))^2*P.gates := by
  apply (axis_gates ..).trans
  apply (Nat.mul_le_mul_left _ (axis_gates (scalars φ v) z P)).trans_eq
  ring

theorem two_axes_correct {R I O : Type} [CommRing R] (φ : ℚ→+*R) (v z : ℕ)
    (P : Circuit (Jet (Jet R (v+1)) (z+1)) I O) (x : I→Jet (Jet R (v+1)) (z+1))
    (o : O) (j : Fin (z+1)) (k : Fin (v+1)) :
    (twoAxes φ v z P).evalMap (RingHom.id R) (fun t => readJet _ t.2 (readJet _ t.1.2 (x t.1.1))) ((o,j),k)=
      readJet _ k (readJet _ j (P.evalMap (RingHom.id _) x o)) := by
  let inputs (t : I×Fin (z+1)) := readJet _ t.2 (x t.1)
  exact (axis_correct φ v (lowerAxis (scalars φ v) z P) inputs (o,j) k).trans
    (congrArg (readJet _ k) (axis_correct (scalars φ v) z P x o j))

theorem dense_axis_gates {R S I O : Type} [CommRing R] [CommRing S] [Algebra R S]
    {a : ℕ} (b : Module.Basis (Fin a) R S) (ha : 0<a) (φ : ℚ→+*S) (z : ℕ)
    (P : Circuit (Jet S (z+1)) I O) :
    (denseCompile b (lowerAxis φ z P)).gates ≤ 8*a^3*(z+1)^2*P.gates := by
  apply (dense_gates b ha _).trans
  apply (Nat.mul_le_mul_left _ (axis_gates φ z P)).trans_eq
  ring

end Paper7.MainSupplied

#print axioms Paper7.MainSupplied.two_axes_correct
#print axioms Paper7.MainSupplied.two_axes_gates
#print axioms Paper7.MainSupplied.dense_axis_gates
