import Paper7.WeightedRawOriginal

/-! The generated instruction addresses and nonconstant opcodes are independent
of the supplied threshold bits. Constant gates are the sole varying records. -/

namespace Paper7.WeightedRaw.Pattern
open SharedCircuit BooleanExpressions DefinitionalCNF

inductive Token (I : Type) where
  | input (i : I)
  | constant
  | nand (a b : ℕ)

def token {I : Type} {n : ℕ} : BoolGate I n → Token I
  | .input i => .input i
  | .constant _ => .constant
  | .nand a b => .nand a.val b.val

def trace {I : Type} : {n : ℕ} → Program (BoolGate I) n → List (Token I)
  | _,.empty => []
  | _,.push p g => token g::trace p

def footprint {I : Type} : Expr I → List (Token I)
  | .input i => [.input i]
  | .constant _ => [.constant]
  | .not a => .nand 0 0 :: footprint a
  | .and a b => .nand 0 0 :: .nand b.charge 0 :: (footprint b ++ footprint a)
  | .or a b => .nand 1 0 :: .nand 1 1 :: .nand b.charge b.charge :: (footprint b ++ footprint a)

theorem output_zero {I : Type} (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) :
    (IndexedNand.build e p).output.val=0 := by cases e <;> rfl

theorem compiled {I : Type} (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) :
    trace (IndexedNand.build e p).body = footprint e ++ trace p := by
  induction e generalizing n with
  | input i => rfl
  | constant b => rfl
  | not a ih =>
    change .nand (IndexedNand.build a p).output.val (IndexedNand.build a p).output.val ::
      trace (IndexedNand.build a p).body = _
    rw [output_zero,ih]; rfl
  | and a b ia ib =>
    change .nand 0 0 :: .nand
      (IndexedNand.old (IndexedNand.build b (IndexedNand.build a p).body) (IndexedNand.build a p).output).val
      (IndexedNand.build b (IndexedNand.build a p).body).output.val ::
      trace (IndexedNand.build b (IndexedNand.build a p).body).body = _
    rw [ib,ia,output_zero]
    simp only [IndexedNand.old,output_zero,(IndexedNand.work b (IndexedNand.build a p).body).1,
      Nat.zero_add,footprint,List.cons_append,List.append_assoc]
  | or a b ia ib =>
    change .nand 1 0 :: .nand
      (IndexedNand.build b (IndexedNand.build a p).body).output.succ.val
      (IndexedNand.build b (IndexedNand.build a p).body).output.succ.val :: .nand
      (IndexedNand.old (IndexedNand.build b (IndexedNand.build a p).body) (IndexedNand.build a p).output).val
      (IndexedNand.old (IndexedNand.build b (IndexedNand.build a p).body) (IndexedNand.build a p).output).val ::
      trace (IndexedNand.build b (IndexedNand.build a p).body).body = _
    rw [ib,ia]
    simp only [IndexedNand.old,Fin.val_succ,output_zero,(IndexedNand.work b (IndexedNand.build a p).body).1,
      Nat.zero_add,footprint,List.cons_append,List.append_assoc]

def erase {I : Type} : Expr I → Expr I
  | .input i => .input i
  | .constant _ => .constant false
  | .not a => .not (erase a)
  | .and a b => .and (erase a) (erase b)
  | .or a b => .or (erase a) (erase b)

theorem erase_charge {I : Type} (e : Expr I) : (erase e).charge=e.charge := by
  induction e <;> simp_all [erase,Expr.charge]

theorem footprint_erase {I : Type} (e : Expr I) : footprint (erase e)=footprint e := by
  induction e <;> simp_all [erase,footprint,erase_charge]

theorem less_same {I : Type} (n : ℕ) (a : Fin n → I) (b c : Fin n → Bool) :
    erase (FiniteThreshold.lessConstant a b)=erase (FiniteThreshold.lessConstant a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [FiniteThreshold.lessConstant,erase]
    rw [ih]

theorem guard_same {r : ℕ} (w : Fin r → ℕ)
    (b c : (i : Fin r) → Bool → (Fin (w i) → Bool)) (i : Fin r) :
    erase (WeightedCNF.guard w b i)=erase (WeightedCNF.guard w c i) := by
  simp only [WeightedCNF.guard,erase]
  rw [less_same _ _ (b i true) (c i true),less_same _ _ (b i false) (c i false)]

def blankAll {I : Type} : List (Expr I) → Expr I
  | [] => .constant false
  | e::es => .and e (blankAll es)

theorem all_erase {I : Type} (es : List (Expr I)) : erase (all es)=blankAll (es.map erase) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [all,erase,List.map_cons,blankAll,ih]

theorem formula_same {r : ℕ} (w : Fin r → ℕ)
    (b c : (i : Fin r) → Bool → (Fin (w i) → Bool)) (S : Expr (Fin r)) :
    footprint (WeightedCNF.formula w b S)=footprint (WeightedCNF.formula w c S) := by
  rw [←footprint_erase (WeightedCNF.formula w b S),←footprint_erase (WeightedCNF.formula w c S)]
  congr 1
  simp only [WeightedCNF.formula,erase,all_erase,List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext i
  exact guard_same w b c i

theorem instructions_same {r : ℕ} (w : Fin r → ℕ)
    (b c : (i : Fin r) → Bool → (Fin (w i) → Bool)) (S : Expr (Fin r)) :
    trace (IndexedNand.build (WeightedCNF.formula w b S) .empty).body =
      trace (IndexedNand.build (WeightedCNF.formula w c S) .empty).body := by
  rw [compiled,compiled,formula_same w b c S]

end Paper7.WeightedRaw.Pattern
#print axioms Paper7.WeightedRaw.Pattern.instructions_same
