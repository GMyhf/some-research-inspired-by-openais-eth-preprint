import Paper7.FinitePrecisionSlotEmbedding
import Paper7.FinitePrecisionAffinePair

/-! A shared, charged circuit implementing the raw-to-ordinary slot
substitution before any coefficient is taken. -/

namespace Paper7.ProductContraction

open TreeDescent FiniteArithmetic HomogeneousCompilation MvPolynomial
open scoped BigOperators

variable {J A I R S : Type} [Fintype J] [Fintype A] [DecidableEq A] [CommRing R] [CommRing S]

attribute [local instance] Classical.propDecidable

noncomputable def liftExpr (c : Bool) (put : (J→A)→I) (z : J→Bool⊕A) : Expr R I :=
  if z=special c then .binary .mul (.atom (.inr (-1))) (finiteSum (fun i=>.atom (.inl (put i))))
  else if h : ∃i,ordinary i=z then .atom (.inl (put h.choose)) else .atom (.inr 0)

theorem liftExpr_value (φ : R→+*S) (x : I→S) (c : Bool) (put : (J→A)→I) (z : J→Bool⊕A) :
    (liftExpr c put z).evalMap φ x=slotLift c (fun i=>x (put i)) z := by
  unfold liftExpr slotLift
  split_ifs
  · simp only [Expr.evalMap,Wire.evalMap,Sum.elim_inr,TreeDescent.Op.eval,map_neg,map_one,
      finiteSum,sumExpr_evalMap,Sum.elim_inl,neg_one_mul]
    exact congrArg Neg.neg (Equiv.sum_comp (Fintype.equivFin (J→A)).symm (fun i=>x (put i)))
  · rfl
  · exact map_zero _

theorem liftExpr_cost (c : Bool) (put : (J→A)→I) (z : J→Bool⊕A) :
    (liftExpr (R:=R) c put z).ops=if z=special c then Fintype.card (J→A)+1 else 0 := by
  unfold liftExpr;split_ifs <;> simp [Expr.ops,finiteSum_ops]

variable {E V L U : Type} [Fintype E] [DecidableEq E] [Fintype V] [Fintype L] [Fintype U]
  [DecidableEq V] [DecidableEq L] [DecidableEq U]

noncomputable def sideLift (k : E→V) (c : Bool) (put : Raw k A→I) : Circuit R I (Raw k (Bool⊕A)) :=
  collect (fun z=>liftExpr c (fun i=>put ⟨z.1,i⟩) z.2)

def liftWork (k : E→V) (A : Type) [Fintype A] := ∑v,(Fintype.card (Ports k v→A)+1)

theorem sideLift_cost (k : E→V) (c : Bool) (put : Raw k A→I) :
    (sideLift (R:=R) k c put).gates=liftWork k A := by
  rw [sideLift,collect_ops,Fintype.sum_sigma]
  simp [liftExpr_cost,liftWork]

private theorem collect_eval {K : Type} [Fintype K] (f : K→Expr R I) (φ : R→+*S) (x : I→S) (j : K) :
    (collect f).evalMap φ x j=(f j).evalMap φ x := by
  simp [collect,Circuit.evalMap,Wire.evalMap,expr_compile]

theorem sideLift_value (φ : R→+*S) (x : I→S) (k : E→V) (c : Bool) (put : Raw k A→I)
    (v : V) (z : Ports k v→Bool⊕A) :
    (sideLift k c put).evalMap φ x ⟨v,z⟩=slotLift c (fun i=>x (put ⟨v,i⟩)) z := by
  rw [sideLift,collect_eval]
  exact liftExpr_value φ x c _ z

noncomputable def liftCircuit (l : E→L) (u : E→U) : Circuit R (RawPair l u A) (RawPair l u (Bool⊕A)) :=
  .par (sideLift l false Sum.inl) (sideLift u true Sum.inr)

theorem liftCircuit_cost (l : E→L) (u : E→U) :
    (liftCircuit (R:=R) (A:=A) l u).gates=liftWork l A+liftWork u A := by
  simp [liftCircuit,Circuit.gates,sideLift_cost]

theorem liftCircuit_values (φ : R→+*S) (l : E→L) (u : E→U) (x : RawPair l u A→S) :
    (liftCircuit l u).evalMap φ x=liftInputs l u x := by
  funext z
  rcases z with ⟨v,z⟩|⟨v,z⟩
  · exact sideLift_value φ x l false Sum.inl v z
  · exact sideLift_value φ x u true Sum.inr v z

variable (l : E→L) (u : E→U)

noncomputable def extractCircuit (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) :
    Circuit (ZMod 2) (RawPair l u A) Unit :=
  .seq (liftCircuit l u)
    (RadixGrid.lowerProgram ((UnitCircuit.compile t.program).body.mapConstants (Int.castRingHom (ZMod 2)))
       ((UnitCircuit.compile t.program).numerator t.output))

theorem extractCircuit_polynomial (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) :
    (extractCircuit l u t).evalMap C X ()=
      slotSubst l u (MvPolynomial.map (Int.castRingHom (ZMod 2)) (UnitCircuit.num t)) := by
  unfold extractCircuit
  simp only [Circuit.evalMap,liftCircuit_values,RadixGrid.lowerProgram_values]
  rw [←ArithmeticCompilation.formal_eval₂,ScalarExtensionCompilation.formal_map]
  rfl

theorem extractCircuit_cost (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) :
    (extractCircuit l u t).gates≤liftWork l A+liftWork u A+8*t.length+2 := by
  unfold extractCircuit
  rw [Circuit.gates,liftCircuit_cost]
  have hc := RadixGrid.lowerProgram_cost ((UnitCircuit.compile t.program).body.mapConstants (Int.castRingHom (ZMod 2)))
       ((UnitCircuit.compile t.program).numerator t.output)
  have hp := UnitCircuit.compile_cost t.program
  omega

#print axioms liftCircuit_values
#print axioms extractCircuit_polynomial
#print axioms extractCircuit_cost

end Paper7.ProductContraction
