import Paper7.FiniteArithmetic

namespace Paper7.FiniteArithmetic

open TreeDescent
open scoped BigOperators

variable {R S : Type*} {I J O : Type}

def wireMap (f : R → S) : Wire R I → Wire S I := Sum.map id f

def circuitMap (f : R → S) : {I O : Type} → Circuit R I O → Circuit S I O
  | _, _, .wiring w => .wiring (fun i => wireMap f (w i))
  | _, _, .gate op a b => .gate op (wireMap f a) (wireMap f b)
  | _, _, .seq p q => .seq (circuitMap f p) (circuitMap f q)
  | _, _, .par p q => .par (circuitMap f p) (circuitMap f q)
  | _, _, .bundle ps => .bundle fun i => circuitMap f (ps i)

def exprMap (f : R → S) : Expr R I → Expr S I
  | .atom w => .atom (wireMap f w)
  | .binary op a b => .binary op (exprMap f a) (exprMap f b)

theorem circuitMap_cost (f : R → S) (p : Circuit R I O) : (circuitMap f p).gates=p.gates := by
  induction p <;> simp_all [circuitMap,Circuit.gates]

theorem exprMap_compile (f : R → S) (e : Expr R I) :
    circuitMap f e.compile=(exprMap f e).compile := by
  induction e <;> simp_all [exprMap,Expr.compile,circuitMap,wireMap]

variable [CommSemiring R] [CommSemiring S]

theorem sumExpr_map (f : R →+* S) (n : ℕ) (e : Fin n → Expr R I) :
    exprMap f (sumExpr n e)=sumExpr n (fun i => exprMap f (e i)) := by
  induction n with
  | zero => simp [sumExpr,exprMap,wireMap]
  | succ n ih => simp [sumExpr,exprMap,ih]

theorem prodExpr_map (f : R →+* S) (n : ℕ) (e : Fin n → Expr R I) :
    exprMap f (prodExpr n e)=prodExpr n (fun i => exprMap f (e i)) := by
  induction n with
  | zero => simp [prodExpr,exprMap,wireMap]
  | succ n ih => simp [prodExpr,exprMap,ih]

theorem finiteSum_map [Fintype J] (f : R →+* S) (e : J → Expr R I) :
    exprMap f (finiteSum e)=finiteSum (fun i => exprMap f (e i)) := by
  rw [finiteSum,sumExpr_map]
  rfl

theorem finiteProd_map [Fintype J] (f : R →+* S) (e : J → Expr R I) :
    exprMap f (finiteProd e)=finiteProd (fun i => exprMap f (e i)) := by
  rw [finiteProd,prodExpr_map]
  rfl

theorem collect_map [Fintype J] (f : R →+* S) (e : J → Expr R I) :
    circuitMap f (collect e)=collect (fun j => exprMap f (e j)) := by
  simp [collect,circuitMap,exprMap_compile,wireMap]

theorem circuit_naturality (f : R →+* S) (p : Circuit R I O) (x : I → R) (o : O) :
    evaluate (circuitMap f p) (f ∘ x) o=f (evaluate p x o) := by
  induction p with
  | wiring w => cases h : w o <;> simp [circuitMap,evaluate,wireMap,h,Function.comp_def]
  | gate op a b =>
    cases op <;> cases a <;> cases b <;>
      simp [circuitMap,evaluate,wireMap,operation,Function.comp_def]
  | seq p q hp hq =>
    change evaluate (circuitMap f q) (evaluate (circuitMap f p) (f ∘ x)) o=_
    have he : evaluate (circuitMap f p) (f ∘ x)=f ∘ evaluate p x := funext (hp x)
    rw [he,hq]
    rfl
  | par p q hp hq =>
    cases o with
    | inl a => exact hp x a
    | inr b => exact hq x b
  | bundle ps ih => exact ih o x ()

#print axioms circuitMap_cost
#print axioms collect_map
#print axioms circuit_naturality

end Paper7.FiniteArithmetic
