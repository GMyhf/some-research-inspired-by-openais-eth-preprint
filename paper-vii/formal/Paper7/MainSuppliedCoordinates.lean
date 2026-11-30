import Paper7.FinitePrecisionScalarization
import Paper7.MainScalarJets

/-! Coordinate compilation of an arbitrary shared arithmetic circuit.
The program translates each original arithmetic node once. Coordinate views
are wiring and supplied acquisition and readout are separate actual circuits. -/
namespace Paper7.MainSupplied

open TreeDescent HomogeneousCompilation
open scoped BigOperators

def coordinateWire {R S : Type*} {I : Type} {e : ℕ} (constant : R→Fin e→S) (w : Wire R I)
    (j : Fin e) : Wire S (I×Fin e) :=
  match w with
  | .inl i => .inl (i,j)
  | .inr a => .inr (constant a j)

def translate {R S : Type*} {e : ℕ} (constant : R→Fin e→S)
    (node : Op→Circuit S (Fin e ⊕ Fin e) (Fin e)) :
    {I O : Type} → Circuit R I O → Circuit S (I×Fin e) (O×Fin e)
  | _,_,.wiring w => .wiring fun t => coordinateWire constant (w t.1) t.2
  | _,_,.gate op a b =>
    .seq (.wiring (Sum.elim (coordinateWire constant a) (coordinateWire constant b)))
      (.seq (node op) (.wiring fun t => .inl t.2))
  | _,_,.seq p q => .seq (translate constant node p) (translate constant node q)
  | _,_,.par p q =>
    .seq (.par (translate constant node p) (translate constant node q))
      (.wiring fun t => match t.1 with
        | .inl i => .inl (.inl (i,t.2))
        | .inr i => .inl (.inr (i,t.2)))
  | _,_,.bundle ps => RadixGrid.gather _ (fun j => translate constant node (ps j))

/-- Sum the true scalar-node prices, preserving fan-out and projections. -/
def exactCharge {R : Type*} (cost : Op→ℕ) : {I O : Type} → Circuit R I O → ℕ
  | _,_,.wiring _ => 0
  | _,_,.gate op _ _ => cost op
  | _,_,.seq p q | _,_,.par p q => exactCharge cost p+exactCharge cost q
  | _,_,.bundle qs => ∑ i, exactCharge cost (qs i)

theorem translate_charge {R S : Type*} {I O : Type} {e : ℕ} (constant : R→Fin e→S)
    (node : Op→Circuit S (Fin e ⊕ Fin e) (Fin e)) (P : Circuit R I O) :
    (translate constant node P).gates=exactCharge (fun op => (node op).gates) P := by
  induction P with
  | wiring => rfl
  | gate => simp [translate,Circuit.gates,exactCharge]
  | seq _ _ h g | par _ _ h g => simp [translate,Circuit.gates,exactCharge,h,g]
  | bundle ps ih => simp [translate,RadixGrid.gather_cost,exactCharge,ih]

theorem charge_bound {R : Type*} {I O : Type} (cost : Op→ℕ) (price : ℕ)
    (bound : ∀ op, cost op≤price) (P : Circuit R I O) : exactCharge cost P≤price*P.gates := by
  induction P with
  | wiring => simp [exactCharge,Circuit.gates]
  | gate op _ _ => simpa only [exactCharge,Circuit.gates,Nat.mul_one] using bound op
  | seq _ _ h g | par _ _ h g => simpa only [exactCharge,Circuit.gates,Nat.mul_add] using Nat.add_le_add h g
  | bundle ps ih => simp only [exactCharge,Circuit.gates,Finset.mul_sum];exact Finset.sum_le_sum (fun i _ => ih i)

theorem translate_correct {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {I O : Type} {e : ℕ} (φ : R→+*T) (ψ : S→+*U) (read : T→Fin e→U)
    (constant : R→Fin e→S) (node : Op→Circuit S (Fin e ⊕ Fin e) (Fin e))
    (lit : ∀ c j, ψ (constant c j)=read (φ c) j)
    (gate : ∀ op x y j, (node op).evalMap ψ (Sum.elim (read x) (read y)) j=read (op.eval x y) j)
    (P : Circuit R I O) (x : I→T) (o : O) (j : Fin e) :
    (translate constant node P).evalMap ψ (fun t => read (x t.1) t.2) (o,j)=read (P.evalMap φ x o) j := by
  have wire {I : Type} (v : I→T) (w : Wire R I) (t : Fin e) :
      (coordinateWire constant w t).evalMap ψ (fun k => read (v k.1) k.2)=read (w.evalMap φ v) t := by
    cases w with
    | inl => rfl
    | inr c => exact lit c t
  induction P generalizing j with
  | wiring f => exact wire x (f o) j
  | gate op a b =>
    have inputs : (fun i => (Sum.elim (coordinateWire constant a) (coordinateWire constant b) i).evalMap ψ
        (fun k => read (x k.1) k.2))=Sum.elim (read (a.evalMap φ x)) (read (b.evalMap φ x)) := by
      funext z
      cases z with
      | inl i => exact wire x a i
      | inr i => exact wire x b i
    change (node op).evalMap ψ (fun i => (Sum.elim (coordinateWire constant a) (coordinateWire constant b) i).evalMap ψ (fun k => read (x k.1) k.2)) j=_
    rw [inputs]
    exact gate .. 
  | seq p q hp hq =>
    change (translate constant node q).evalMap ψ ((translate constant node p).evalMap ψ _) (o,j)=_
    have split : (translate constant node p).evalMap ψ (fun t => read (x t.1) t.2)=
        (fun t => read (p.evalMap φ x t.1) t.2) := funext fun t => hp x t.1 t.2
    rw [split]
    exact hq _ o j
  | par p q hp hq => cases o with
    | inl i => exact hp x i j
    | inr i => exact hq x i j
  | bundle ps ih => exact (RadixGrid.gather_values ψ _ _ _ o j).trans (ih o x () j)

end Paper7.MainSupplied

#print axioms Paper7.MainSupplied.translate_correct
#print axioms Paper7.MainSupplied.translate_charge
