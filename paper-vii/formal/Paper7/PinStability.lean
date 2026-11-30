import Paper7.WeightedCNF

/-! The weighted compiler has one fixed clause skeleton. Only polarities of
unit clauses can depend on the supplied numerical threshold bits. -/

namespace Paper7.PinStability

open SharedCircuit BooleanExpressions DefinitionalCNF FiniteThreshold WeightedCNF

variable {I : Type*}

def eraseGate {n : ℕ} : BoolGate I n → BoolGate I n
  | .input i => .input i
  | .constant _ => .constant false
  | .nand i j => .nand i j

def eraseProgram : {n : ℕ} → Program (BoolGate I) n → Program (BoolGate I) n
  | _, .empty => .empty
  | _, .push p g => .push (eraseProgram p) (eraseGate g)

def eraseExpr : Expr I → Expr I
  | .input i => .input i
  | .constant _ => .constant false
  | .not a => .not (eraseExpr a)
  | .and a b => .and (eraseExpr a) (eraseExpr b)
  | .or a b => .or (eraseExpr a) (eraseExpr b)

def eraseBuilt {n : ℕ} (b : Built I n) : Built I n :=
  ⟨b.length,eraseProgram b.body,b.old,b.output⟩

private def appendNot {n : ℕ} (b : Built I n) : Built I n :=
  ⟨b.length+1,.push b.body (.nand b.output b.output),fun i => (b.old i).succ,0⟩

private def appendAnd {n : ℕ} (l : Built I n) (r : Built I l.length) : Built I n :=
  ⟨r.length+2,.push (.push r.body (.nand (r.old l.output) r.output)) (.nand 0 0),
    fun i => (r.old (l.old i)).succ.succ,0⟩

private def appendOr {n : ℕ} (l : Built I n) (r : Built I l.length) : Built I n :=
  ⟨r.length+3,.push (.push (.push r.body (.nand (r.old l.output) (r.old l.output)))
      (.nand r.output.succ r.output.succ)) (.nand 1 0),
    fun i => (r.old (l.old i)).succ.succ.succ,0⟩

theorem build_erase (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) :
    eraseBuilt (build e p) = build (eraseExpr e) (eraseProgram p) := by
  induction e generalizing n with
  | input i => rfl
  | constant b => rfl
  | not a ih =>
    exact congrArg appendNot (ih p)
  | and a b ia ib =>
    exact (congrArg (fun r => appendAnd (eraseBuilt (build a p)) r) (ib (build a p).body)).trans
      (congrArg (fun l => appendAnd l (build (eraseExpr b) l.body)) (ia p))
  | or a b ia ib =>
    exact (congrArg (fun r => appendOr (eraseBuilt (build a p)) r) (ib (build a p).body)).trans
      (congrArg (fun l => appendOr l (build (eraseExpr b) l.body)) (ia p))

def erasePin (c : Clause I) : Clause I :=
  match c with
  | [(i,_)] => [(i,false)]
  | c => c

def erasePins (F : CNF I) : CNF I := F.map erasePin

theorem erasePin_rename {J : Type*} (f : I → J) (c : Clause I) :
    erasePin (c.map (fun l => (f l.1,l.2))) =
      (erasePin c).map (fun l => (f l.1,l.2)) := by
  cases c with
  | nil => rfl
  | cons l c =>
    cases c with
    | nil => rfl
    | cons k rest => rfl

theorem erasePins_rename {J : Type*} (f : I → J) (F : CNF I) :
    erasePins (rename f F) = rename f (erasePins F) := by
  unfold erasePins rename
  simp only [List.map_map]
  apply List.map_congr_left
  intro c _
  exact erasePin_rename f c

theorem encode_erase {n : ℕ} (p : Program (BoolGate I) n) :
    erasePins (encode (eraseProgram p)) = erasePins (encode p) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    simp only [eraseProgram,encode,erasePins,List.map_append]
    change erasePins (rename liftVar (encode (eraseProgram p))) ++ _ =
      erasePins (rename liftVar (encode p)) ++ _
    rw [erasePins_rename,erasePins_rename,ih]
    congr 1
    cases g <;> simp [eraseGate,gateClauses,erasePin]

theorem output_erase {n : ℕ} (p : Program (BoolGate I) n) (out : Fin n) :
    erasePins (withOutput (eraseProgram p) out) = erasePins (withOutput p out) := by
  simp only [withOutput,erasePins,List.map_append]
  change erasePins (encode (eraseProgram p)) ++ _ = erasePins (encode p) ++ _
  rw [encode_erase]

def skeleton (e : Expr I) : (n : ℕ) × CNF (I ⊕ Fin n) :=
  let b := build e .empty
  ⟨b.length,erasePins (withOutput b.body b.output)⟩

theorem skeleton_erase (e : Expr I) : skeleton (eraseExpr e) = skeleton e := by
  let pack (b : Built I 0) : (n : ℕ) × CNF (I ⊕ Fin n) :=
    ⟨b.length,erasePins (withOutput b.body b.output)⟩
  have he := congrArg pack (build_erase e Program.empty)
  have hc : pack (eraseBuilt (build e Program.empty)) = skeleton e := by
    dsimp only [pack,eraseBuilt,skeleton]
    rw [output_erase]
  exact he.symm.trans hc

theorem lessConstant_erase {n : ℕ} (a : Fin n → I) (b c : Fin n → Bool) :
    eraseExpr (lessConstant a b) = eraseExpr (lessConstant a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lessConstant,eraseExpr]
    rw [ih]

def allErased : List (Expr I) → Expr I
  | [] => .constant false
  | a::rest => .and a (allErased rest)

theorem all_erase (es : List (Expr I)) :
    eraseExpr (BooleanExpressions.all es) = allErased (es.map eraseExpr) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [BooleanExpressions.all,allErased,eraseExpr,ih]

theorem weighted_skeleton {r : ℕ} (width : Fin r → ℕ)
    (u v : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    skeleton (WeightedCNF.formula width u source) =
      skeleton (WeightedCNF.formula width v source) := by
  have hg : eraseExpr ∘ WeightedCNF.guard width u = eraseExpr ∘ WeightedCNF.guard width v := by
    funext i
    simp only [Function.comp_apply,WeightedCNF.guard,eraseExpr]
    rw [lessConstant_erase _ (u i true) (v i true),
      lessConstant_erase _ (u i false) (v i false)]
  rw [← skeleton_erase (WeightedCNF.formula width u source),
    ← skeleton_erase (WeightedCNF.formula width v source)]
  congr 1
  simp only [WeightedCNF.formula,eraseExpr,all_erase,List.map_ofFn]
  rw [hg]

#print axioms build_erase
#print axioms erasePin_rename
#print axioms encode_erase
#print axioms output_erase
#print axioms skeleton_erase
#print axioms lessConstant_erase
#print axioms weighted_skeleton

end Paper7.PinStability
