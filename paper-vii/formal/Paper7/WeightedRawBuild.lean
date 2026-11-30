import Paper7.WeightedRawInput
import Paper7.FinitePrecisionAddressWriter

/-! Construct the M1 comparisons from sequential bit reads.  Threshold values
are never expanded by an integer search. Each stored bit is consumed once,
then reused in the fixed Boolean comparison fragment. The source clause scan
also handles empty clauses and an empty conjunction explicitly. -/

namespace Paper7.WeightedRaw.Build
open BitStream DefinitionalCNF WeightedCNF BooleanExpressions SharedCircuit
open scoped BigOperators

structure Scan (I : Type) where
  expression : Expr I
  reads : ℕ
  nodes : ℕ

def less {I : Type} : (n : ℕ) → (Fin n → I) → Tape → Scan I
  | 0, _, _ => ⟨.constant false,0,1⟩
  | n+1, id, xs =>
    let b := headBit xs
    let t := less n (fun i => id i.succ) (tailBits xs)
    ⟨.or (.and (.not (.input (id 0))) (.constant b))
        (.and (.or (.and (.input (id 0)) (.constant b))
          (.and (.not (.input (id 0))) (.not (.constant b)))) t.expression),
      t.reads+1,t.nodes+23⟩

theorem less_spec {I : Type} (n : ℕ) (id : Fin n → I) (b : Fin n → Bool) :
    less n id (List.ofFn b) = ⟨FiniteThreshold.lessConstant id b,n,23*n+1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,less,tailBits,headBit,ih]
    simp only [FiniteThreshold.lessConstant]
    congr 1

theorem vector_bits (n : ℕ) (b : Fin n → Bool) (tail : Tape) :
    (vector Codec.flag n).put b tail = List.ofFn b ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b 0 :: (vector Codec.flag n).put (fun i => b i.succ) tail = _
    rw [ih,List.ofFn_succ]; rfl

def clause {r : ℕ} : Clause (Fin r) → Scan (Fin r)
  | [] => ⟨.constant false,0,1⟩
  | l::ls =>
    let t := clause ls
    ⟨.or (literalExpr l) t.expression,t.reads+(addressWidth r+1),t.nodes+5⟩

theorem clause_spec {r : ℕ} (C : Clause (Fin r)) :
    clause C = ⟨clauseExpr C,C.length*(addressWidth r+1),5*C.length+1⟩ := by
  induction C with
  | nil => simp [clause,clauseExpr]
  | cons l C ih =>
    rw [clause,ih]
    simp only [clauseExpr,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    congr 1; omega

def source {r : ℕ} : CNF (Fin r) → Scan (Fin r)
  | [] => ⟨.constant true,1,1⟩
  | C::F =>
    let c := clause C
    let f := source F
    ⟨.and c.expression f.expression,c.reads+f.reads+(C.length+2),c.nodes+f.nodes+2⟩

theorem source_spec {r : ℕ} (F : CNF (Fin r)) :
    source F = ⟨sourceExpr F,(BitStream.formula (address r)).size F,
      5*(F.map List.length).sum+3*F.length+1⟩ := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [source,clause_spec,ih,formula_size,formula_size]
    simp only [sourceExpr,List.map_cons,all,List.sum_cons,List.length_cons,
      Nat.mul_add,Nat.add_mul,Nat.mul_one]
    congr 1 <;> ring

def guard (p : Input) (i : Fin p.1.length) : Scan (WeightedCNF.Input (width p)) :=
  let a := less (width p i) (fun j => Sum.inr ⟨i,j⟩) (List.ofFn (weight p i false))
  let b := less (width p i) (fun j => Sum.inr ⟨i,j⟩) (List.ofFn (weight p i true))
  ⟨.or (.and (.input (.inl i)) b.expression)
      (.and (.not (.input (.inl i))) a.expression),
    a.reads+b.reads,a.nodes+b.nodes+10⟩

theorem guard_spec (p : Input) (i : Fin p.1.length) :
    guard p i = ⟨WeightedCNF.guard (width p) (weight p) i,2*width p i,46*width p i+12⟩ := by
  rw [guard,less_spec,less_spec]
  simp only [WeightedCNF.guard]
  congr 1 <;> omega

def guards (p : Input) : List (Fin p.1.length) → Scan (WeightedCNF.Input (width p))
  | [] => ⟨.constant true,0,1⟩
  | i::is =>
    let a := guard p i
    let b := guards p is
    ⟨.and a.expression b.expression,a.reads+b.reads,a.nodes+b.nodes+2⟩

theorem guards_spec (p : Input) (is : List (Fin p.1.length)) :
    guards p is = ⟨all (is.map (WeightedCNF.guard (width p) (weight p))),
      2*(is.map (width p)).sum,46*(is.map (width p)).sum+14*is.length+1⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [guards,guard_spec,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons,all,Nat.mul_add,Nat.mul_one]
    congr 1; omega

def expression (p : Input) : Scan (WeightedCNF.Input (width p)) :=
  let a := source p.2
  let b := guards p (List.finRange p.1.length)
  ⟨.and (a.expression.map Sum.inl) b.expression,a.reads+b.reads,a.nodes+b.nodes+2⟩

theorem expression_spec (p : Input) :
    (expression p).expression = WeightedCNF.formula (width p) (weight p) (sourceExpr p.2) ∧
    (expression p).reads = (BitStream.formula (address p.1.length)).size p.2+2*totalWidth p ∧
    (expression p).nodes = SerializedWeights.budget (width p) p.2 := by
  rw [expression,source_spec,guards_spec]
  have sw : ((List.finRange p.1.length).map (width p)).sum = totalWidth p := by
    rw [←List.ofFn_eq_map,List.sum_ofFn]; rfl
  rw [sw,List.length_finRange]
  refine ⟨?_,rfl,?_⟩
  · simp only [WeightedCNF.formula,List.ofFn_eq_map]
  · unfold SerializedWeights.budget totalWidth
    dsimp only
    omega

def nand (p : Input) : IndexedNand.Frame (WeightedCNF.Input (width p)) 0 :=
  IndexedNand.build (expression p).expression .empty

theorem nand_exact (p : Input) :
    IndexedNand.native (nand p) = SerializedWeights.buildSource (width p) (value p) p.2 := by
  rw [nand,IndexedNand.certified,(expression_spec p).1]
  have same : (fun i b => FiniteThreshold.digits (width p i) (value p i b)) = weight p := by
    funext i b; exact actual_bits p i b
  rw [SerializedWeights.buildSource,same]

theorem nand_work (p : Input) :
    (nand p).length ≤ 46*(file.bits p).length ∧
    (nand p).visits ≤ 46*(file.bits p).length ∧
    (expression p).nodes ≤ 46*(file.bits p).length := by
  have a := IndexedNand.work (expression p).expression (.empty : Program (BoolGate _) 0)
  change (nand p).span = _ ∧ (nand p).visits ≤ _ at a
  have b := (nand p).size_eq
  have c := congrArg Built.length (nand_exact p)
  change (nand p).length = _ at c
  have d := SerializedWeights.gates (width p) (value p) p.2
  have e := raw_gate_bound p
  have f := (expression_spec p).2.2
  exact ⟨by omega,by omega,by omega⟩

end Paper7.WeightedRaw.Build
#print axioms Paper7.WeightedRaw.Build.expression_spec
#print axioms Paper7.WeightedRaw.Build.nand_exact
#print axioms Paper7.WeightedRaw.Build.nand_work
