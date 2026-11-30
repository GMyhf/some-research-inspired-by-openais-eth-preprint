import Paper7.WeightedRawPattern

/-! Fixed incidence for M1: erasing only unit-clause polarities makes the
actual generated CNF independent of the threshold values. Variable names,
all nonunit signs, clause order, gate count, and output name are retained. -/

namespace Paper7.WeightedRaw.Pattern
open SharedCircuit BooleanExpressions DefinitionalCNF

def maskClause {V : Type} : Clause V → Clause V
  | [(v,_)] => [(v,false)]
  | c => c

def mask {V : Type} (F : CNF V) : CNF V := F.map maskClause

theorem maskClause_map {V W : Type} (f : V → W) (C : Clause V) :
    maskClause (C.map (fun l => (f l.1,l.2))) =
      (maskClause C).map (fun l => (f l.1,l.2)) := by
  cases C with
  | nil => rfl
  | cons l C => cases C <;> rfl

theorem mask_rename {V W : Type} (f : V → W) (F : CNF V) :
    mask (rename f F) = rename f (mask F) := by
  simp only [mask,rename,List.map_map]
  apply List.map_congr_left
  intro C _
  exact maskClause_map f C

theorem mask_append {V : Type} (A B : CNF V) : mask (A++B)=mask A++mask B := List.map_append

theorem rename_append {V W : Type} (f : V → W) (A B : CNF V) :
    rename f (A++B)=rename f A++rename f B := List.map_append

def natural {I : Type} {n : ℕ} : I ⊕ Fin n → I ⊕ ℕ := Sum.map id Fin.val
def shift {I : Type} : I ⊕ ℕ → I ⊕ ℕ := Sum.map id Nat.succ

theorem natural_lift {I : Type} {n : ℕ} (F : CNF (I ⊕ Fin n)) :
    rename natural (rename liftVar F) = rename shift (rename natural F) := by
  unfold rename
  simp only [List.map_map]
  apply List.map_congr_left
  intro C _
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro l _
  rcases l with ⟨v,b⟩
  cases v <;> rfl

def tokenRows {I : Type} : Token I → CNF (I ⊕ ℕ)
  | .input i => [[(.inr 0,false),(.inl i,true)],[(.inr 0,true),(.inl i,false)]]
  | .constant => [[(.inr 0,false)]]
  | .nand a b => [[(.inr (a+1),true),(.inr 0,true)],
      [(.inr (b+1),true),(.inr 0,true)],
      [(.inr (a+1),false),(.inr (b+1),false),(.inr 0,false)]]

def traceRows {I : Type} : List (Token I) → CNF (I ⊕ ℕ)
  | [] => []
  | t::ts => rename shift (traceRows ts) ++ tokenRows t

theorem gate_mask {I : Type} {n : ℕ} (g : BoolGate I n) :
    mask (rename natural (gateClauses g)) = tokenRows (token g) := by cases g <;> rfl

theorem encode_mask {I : Type} {n : ℕ} (p : Program (BoolGate I) n) :
    mask (rename natural (encode p)) = traceRows (trace p) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    rw [encode,rename_append,mask_append,natural_lift,mask_rename,ih,gate_mask]
    rfl

theorem output_mask {I : Type} {n : ℕ} (p : Program (BoolGate I) n) (o : Fin n) :
    mask (rename natural (withOutput p o)) = traceRows (trace p) ++ [[(.inr o.val,false)]] := by
  rw [withOutput,rename_append,mask_append,encode_mask]
  rfl

theorem original_units {r : ℕ} (w : Fin r → ℕ)
    (b c : (i : Fin r) → Bool → (Fin (w i) → Bool)) (S : Expr (Fin r)) :
    let a := IndexedNand.build (WeightedCNF.formula w b S) .empty
    let d := IndexedNand.build (WeightedCNF.formula w c S) .empty
    a.length=d.length ∧
    mask (rename natural (withOutput a.body a.output)) =
      mask (rename natural (withOutput d.body d.output)) := by
  dsimp only
  constructor
  · have a := (IndexedNand.build (WeightedCNF.formula w b S) .empty).size_eq
    have d := (IndexedNand.build (WeightedCNF.formula w c S) .empty).size_eq
    rw [(IndexedNand.work (WeightedCNF.formula w b S) .empty).1,WeightedCNF.formula_charge] at a
    rw [(IndexedNand.work (WeightedCNF.formula w c S) .empty).1,WeightedCNF.formula_charge] at d
    omega
  · rw [output_mask,output_mask,instructions_same w b c S,output_zero,output_zero]

end Paper7.WeightedRaw.Pattern
#print axioms Paper7.WeightedRaw.Pattern.original_units
