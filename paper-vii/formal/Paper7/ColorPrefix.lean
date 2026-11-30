import Paper7.GadgetTabulation
import Paper7.MainScalarJets
import Paper7.CircuitBundles
import Paper7.BooleanMultilinear

/-! Shared full binary prefix arithmetic. All 2^b words are generated once
per physical incidence, with a separate linear complement precomputation. -/

namespace Paper7.ColorPrefix

open TreeDescent FiniteArithmetic GadgetTabulation HomogeneousCompilation MainScalar
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [CommRing S] {I J : Type}

theorem collect_map [Fintype J] (f : R →+* S) (e : J → Expr R I) (x : I → S) (j : J) :
    (collect e).evalMap f x j=(e j).evalMap f x := by
  simp [collect,Circuit.evalMap,Wire.evalMap,expr_compile]

theorem marks_map (f : R →+* S) (n : ℕ) (x : Input n → S) (a : Assignment n) :
    (marks (R:=R) n).evalMap f x a=∏ i, x (i,a i) := by
  induction n with
  | zero => simp [marks,Circuit.evalMap,Wire.evalMap]
  | succ n ih =>
    simp only [marks,Circuit.evalMap,collect_map,Expr.evalMap,Wire.evalMap,
      Op.eval,Sum.elim_inl,Sum.elim_inr]
    rw [ih,Fin.prod_univ_succ]

noncomputable def complements (b : ℕ) : Circuit R (Fin b) (Input b) :=
  collect fun a => if a.2 then .atom (.inl a.1)
    else .binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inr (-1))) (.atom (.inl a.1)))

noncomputable def build (b : ℕ) : Circuit R (Fin b) (Assignment b) :=
  .seq (complements b) (marks b)

theorem complements_cost (b : ℕ) : (complements (R:=R) b).gates=2*b := by
  rw [complements,collect_ops,Fintype.sum_prod_type]
  simp [Expr.ops]
  omega

theorem cost (b : ℕ) : (build (R:=R) b).gates+2=2^(b+1)+2*b := by
  simp only [build,Circuit.gates,complements_cost]
  have hh := marks_gates (R:=R) b
  omega

theorem value (f : R →+* S) (b : ℕ) (x : Fin b → S) (a : Assignment b) :
    (build (R:=R) b).evalMap f x a=∏ i, if a i then x i else 1-x i := by
  rw [build,Circuit.evalMap,marks_map]
  apply Finset.prod_congr rfl
  intro i _
  rw [complements,collect_map]
  cases a i <;> simp [Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]

theorem boolean_value (f : R →+* S) (b : ℕ) (x a : Assignment b) :
    (build (R:=R) b).evalMap f (fun i => BooleanSection.bitValue (x i)) a=if a=x then 1 else 0 := by
  rw [value]
  have hh := BooleanSection.eval_selector (R:=S) a x
  change MvPolynomial.eval (fun i => BooleanSection.bitValue (x i)) (BooleanSection.selector a)=_ at hh
  simpa [BooleanSection.selector,apply_ite] using hh

abbrev LocalInput (d b q : ℕ) := (Fin d × Fin b) ⊕ (Fin d → Fin q)

noncomputable def allPrefixes (d b q : ℕ) :
    Circuit R (LocalInput d b q) (Fin d × Assignment b) :=
  CircuitBundles.bundle d (fun i => .seq (.wiring fun j => .inl (.inl (i,j))) (build b))

noncomputable def localExpr (d b q : ℕ) (code : Fin q → Assignment b) :
    Expr R ((Fin d → Fin q) ⊕ (Fin d × Assignment b)) :=
  finiteSum fun σ => .binary .mul (.atom (.inl (.inl σ)))
    (finiteProd fun i : Fin d => .atom (.inl (.inr (i,code (σ i)))))

noncomputable def localCircuit (d b q : ℕ) (code : Fin q → Assignment b) :
    Circuit R (LocalInput d b q) Unit :=
  .seq (.par (.wiring fun σ => .inl (.inr σ)) (allPrefixes d b q)) (localExpr d b q code).compile

theorem local_cost (d b q : ℕ) (code : Fin q → Assignment b) :
    (localCircuit (R:=R) d b q code).gates+2*d=
      d*(2^(b+1)+2*b)+q^d*(d+2) := by
  have hp := cost (R:=R) b
  simp only [localCircuit,Circuit.gates,zero_add,Expr.compile_ops,allPrefixes,
    CircuitBundles.cost,localExpr,finiteSum_ops,finiteProd_ops,Expr.ops,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    mul_zero,zero_add]
  nlinarith

theorem local_value (f : R →+* S) (d b q : ℕ) (code : Fin q → Assignment b)
    (y : Fin d × Fin b → S) (X : (Fin d → Fin q) → S) :
    (localCircuit (R:=R) d b q code).evalMap f (Sum.elim y X) ()=
      ∑ σ, X σ*∏ i, ∏ j, if code (σ i) j then y (i,j) else 1-y (i,j) := by
  simp only [localCircuit,Circuit.evalMap,expr_compile,localExpr,finiteSum_map,
    Expr.evalMap,Wire.evalMap,Op.eval,Sum.elim_inl,Sum.elim_inr,finiteProd_map]
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (X σ*·)
  apply Finset.prod_congr rfl
  intro i _
  rw [allPrefixes,CircuitBundles.value]
  exact value f b (fun j => y (i,j)) (code (σ i))

#print axioms cost
#print axioms value
#print axioms boolean_value
#print axioms local_cost
#print axioms local_value

end Paper7.ColorPrefix
