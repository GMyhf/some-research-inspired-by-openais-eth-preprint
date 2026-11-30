import Paper7.ReductionVerifierModel
import Paper7.WordMemoryBoundedRelation

/-! A fixed, clocked ordinary verifier gives an actual width-three CNF.
Only the original witness bits are free: all tableau/gate bits have one
extension, so the reduction preserves the original accepting count. -/
namespace Paper7.ReductionLanguages
open WordSimulation WordSimulation.MultiTape GateClauses DefinitionalCNF

def Verifier.block (V : Verifier) (x : Input) (w : ℕ) : Block (Fin w) (Fin 1) :=
  outputBlock V.decider.machine (V.source x w) (V.time x w) (fun _=>.inl V.decider.accept)

theorem Verifier.block_value (V : Verifier) (x : Input) {w : ℕ} (y : Fin w→Bool) :
    (V.block x w).run y 0=
      (run V.decider.machine (V.decider.initial (pair x y)) (V.time x w)).register V.decider.accept := by
  change (tableau _ _ _).run y (.inl V.decider.accept)=_
  rw [tableau_value,Verifier.initial]
  rfl

theorem Verifier.block_price (V : Verifier) (x : Input) (w : ℕ) :
    (V.block x w).gates≤2+V.time x w*stepPrice V.decider.q V.decider.k 2
      (windowSize ((x.1+1)+(x.1+w)) (V.time x w)) := by
  exact (Block.gates_project _ _).le.trans (tableau_price ..)

abbrev Verifier.Var (V : Verifier) (x : Input) (w : ℕ) := Fin w ⊕ Aux (V.block x w)

def Verifier.formula (V : Verifier) (x : Input) (w : ℕ) : CNF (V.Var x w) :=
  accepted (V.block x w) 0

theorem Verifier.formula_iff (V : Verifier) (x : Input) {w : ℕ}
    (y : Fin w→Bool) (z : Aux (V.block x w)→Bool) :
    Holds (V.formula x w) (Sum.elim y z) ↔
      z=gateValues (V.block x w) y ∧ Accepts V.decider (pair x y) := by
  rw [Verifier.formula,accepted_iff,Verifier.block_value,←Verifier.accepts]

def Verifier.solutionEquiv (V : Verifier) (x : Input) (w : ℕ) :
    {z : V.Var x w→Bool // Holds (V.formula x w) z} ≃
      {y : Fin w→Bool // Accepts V.decider (pair x y)} where
  toFun z := ⟨z.val ∘ Sum.inl,by
    have eq : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val := by
      funext i;cases i <;> rfl
    exact ((V.formula_iff x _ _).mp (eq ▸ z.property)).2⟩
  invFun y := ⟨Sum.elim y.val (gateValues (V.block x w) y.val),
    (V.formula_iff x _ _).mpr ⟨rfl,y.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    have eq : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val := by
      funext i;cases i <;> rfl
    have aux := ((V.formula_iff x _ _).mp (eq ▸ z.property)).1
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (congrFun aux j).symm
  right_inv _ := rfl

theorem Verifier.count_exact (V : Verifier) (x : Input) (w : ℕ) :
    Nat.card {z : V.Var x w→Bool // Holds (V.formula x w) z}=
      Nat.card {y : Fin w→Bool // Accepts V.decider (pair x y)} :=
  Nat.card_congr (V.solutionEquiv x w)

theorem Verifier.formula_size (V : Verifier) (x : Input) (w : ℕ) :
    (V.formula x w).length≤4*(V.block x w).gates+1 ∧
      ∀c∈V.formula x w,c.length≤3 := accepted_size _ _

def Verifier.numbers (V : Verifier) (x : Input) (w : ℕ) :
    V.Var x w ≃ Fin (w+(V.block x w).gates) :=
  ((Equiv.refl _).sumCongr (numbered (V.block x w))).trans finSumFinEquiv

def Verifier.numberedFormula (V : Verifier) (x : Input) (w : ℕ) :
    CNF (Fin (w+(V.block x w).gates)) := rename (V.numbers x w) (V.formula x w)

def Verifier.numberedEquiv (V : Verifier) (x : Input) (w : ℕ) :
    {z : Fin (w+(V.block x w).gates)→Bool // Holds (V.numberedFormula x w) z} ≃
      {z : V.Var x w→Bool // Holds (V.formula x w) z} where
  toFun z := ⟨z.val ∘ V.numbers x w,(holds_rename ..).mp z.property⟩
  invFun z := ⟨z.val ∘ (V.numbers x w).symm,(holds_rename ..).mpr (by
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using z.property)⟩
  left_inv z := by apply Subtype.ext;funext i;exact congrArg z.val ((V.numbers x w).apply_symm_apply i)
  right_inv z := by apply Subtype.ext;funext i;exact congrArg z.val ((V.numbers x w).symm_apply_apply i)

theorem Verifier.numbered_count (V : Verifier) (x : Input) (w : ℕ) :
    Nat.card {z : Fin (w+(V.block x w).gates)→Bool // Holds (V.numberedFormula x w) z}=
      Nat.card {y : Fin w→Bool // Accepts V.decider (pair x y)} :=
  Nat.card_congr ((V.numberedEquiv x w).trans (V.solutionEquiv x w))

theorem Verifier.numbered_size (V : Verifier) (x : Input) (w : ℕ) :
    (V.numberedFormula x w).length≤4*(V.block x w).gates+1 ∧
      ∀c∈V.numberedFormula x w,c.length≤3 := by
  constructor
  · simpa [Verifier.numberedFormula,rename] using (V.formula_size x w).1
  · intro c mem
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp mem
    simpa using (V.formula_size x w).2 d hd

theorem np_formula {L : Language} (h : NP L) :
    ∃V : Verifier,∃c d : ℕ,∀x : Input,
      L x ↔ ∃z,Holds (V.numberedFormula x (c*(x.1+1)^d)) z := by
  obtain ⟨V,c,d,rep⟩:=h
  refine ⟨V,c,d,fun x=>?_⟩
  rw [rep x]
  let e := (V.numberedEquiv x (c*(x.1+1)^d)).trans (V.solutionEquiv x (c*(x.1+1)^d))
  constructor
  · rintro ⟨y,yes⟩
    exact ⟨(e.symm ⟨y,yes⟩).val,(e.symm ⟨y,yes⟩).property⟩
  · rintro ⟨z,yes⟩
    exact ⟨(e ⟨z,yes⟩).val,(e ⟨z,yes⟩).property⟩

#print axioms Verifier.numbered_count
#print axioms Verifier.numbered_size
#print axioms np_formula
end Paper7.ReductionLanguages
