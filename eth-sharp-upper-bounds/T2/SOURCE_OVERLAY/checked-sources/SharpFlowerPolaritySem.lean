import SharpFlowerOptimalNormalize

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.Polarity
open Paper7.MainSparse
open ETHSharpOuter.SparseDfs.Flower

/-- This is exactly the expression in CP74 MainUniformSparseCodes.names,
with its final Fin (n*2) transported into our physical Fin (2*n).
Copying only the expression avoids the old surrounding 639-module closure. -/
def sourceName (n : ℕ) : Lit (Fin n) ≃ Fin (2*n) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm n 2))

@[simp] theorem sourceFalse {n : ℕ} (i : Fin n) :
    sourceName n (i,false)=evenLit i := by
  apply Fin.ext
  change (finTwoEquiv.symm false).val+2*i.val=i.val+i.val
  have z : (finTwoEquiv.symm false).val=0 := rfl
  omega

@[simp] theorem sourceTrue {n : ℕ} (i : Fin n) :
    sourceName n (i,true)=oddLit i := by
  apply Fin.ext
  change (finTwoEquiv.symm true).val+2*i.val=i.val+i.val+1
  have z : (finTwoEquiv.symm true).val=1 := rfl
  omega

def swap (n : ℕ) : Fin (2*n) ≃ Fin (2*n) := (sourceName n).symm.trans (actualLitEquiv n).symm

@[simp] theorem swap_even {n : ℕ} (i : Fin n) : swap n (evenLit i)=oddLit i := by
  have q : (sourceName n).symm (evenLit i)=(i,false) := by
    apply (sourceName n).injective
    simp
  exact congrArg (actualSlot (n:=n)) q

@[simp] theorem swap_odd {n : ℕ} (i : Fin n) : swap n (oddLit i)=evenLit i := by
  have q : (sourceName n).symm (oddLit i)=(i,true) := by
    apply (sourceName n).injective
    simp
  exact congrArg (actualSlot (n:=n)) q

def corrected {n : ℕ} (C : Finset (Fin (2*n))) := C.map (swap n).toEmbedding

/-- Every corrected row decodes to precisely the CP74 literal clause, not
merely a formula with the same number of models. -/
theorem literal_semantics {n : ℕ} (C : Finset (Fin (2*n))) :
    transportClause (actualLitEquiv n) (corrected C)=C.map (sourceName n).symm.toEmbedding := by
  unfold transportClause corrected
  rw [Finset.map_map]
  apply congrArg (fun e=>C.map e)
  apply Function.Embedding.ext
  intro a
  change actualLitEquiv n (swap n a)=(sourceName n).symm a
  simp [swap]

theorem assignment_semantics {n : ℕ} (C : Finset (Fin (2*n))) (x : Fin n→Bool) :
    sat x (transportClause (actualLitEquiv n) (corrected C)) ↔
      sat x (C.map (sourceName n).symm.toEmbedding) := by rw [literal_semantics]

def sourceForm {n : ℕ} (R : List (Finset (Fin (2*n)))) : Form (Fin n) :=
  R.toFinset.image (fun C=>C.map (sourceName n).symm.toEmbedding)

theorem formula_semantics {n : ℕ} (R : List (Finset (Fin (2*n)))) :
    relabelRows (R.map corrected) = sourceForm R := by
  ext D
  simp only [relabelRows,sourceForm,Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨S,⟨C,hc,rfl⟩,shape⟩
    exact ⟨C,hc,(literal_semantics C).symm.trans shape⟩
  · rintro ⟨C,hc,shape⟩
    exact ⟨corrected C,⟨C,hc,rfl⟩,(literal_semantics C).trans shape⟩

local instance satDec {n : ℕ} (x : Fin n→Bool) (C : Cl (Fin n)) :
    Decidable (sat x C) := by unfold sat; infer_instance

local instance modelsDec {n : ℕ} (x : Fin n→Bool) (F : Form (Fin n)) :
    Decidable (models F x) := by unfold models; infer_instance
private def fixture : List (Finset (Fin 4)) := [{1,2},{3}]
private def zer : Fin 2→Bool := fun _=>false

/-- (x or not y) and y is false at 00 in CP74 order; silently treating the
same bytes as even-positive makes it true at 00. -/
theorem mixed_signed_fixture :
    ¬models (sourceForm (n:=2) fixture) zer ∧
      models (relabelRows (n:=2) fixture) zer := by decide

private def branchRows : List (Finset (Fin 6)) := [{1,3},{1,5}]
private def heart3 : Cl (Fin 3) := {(0,true)}
private def allTrue : Fin 3→Bool := fun _=>true
private def noX : Fin 3→Bool := fun i=>decide (i.val≠0)
private def F3 := sourceForm (n:=3) branchRows

/-- Correct literal sense at root and both actual source children. Global
polarity reversal leaves counts invariant, so the fixture checks specific
assignments and the exact inserted unit clauses. -/
theorem branch_polarity_fixture :
    violation F3 2 2 heart3 ∧ models F3 allTrue ∧ models (left F3 2 heart3) allTrue ∧
      models (right F3 2 heart3) noX ∧
      right F3 2 heart3 = ({{(0,false)},{(1,true)},{(2,true)}} : Form (Fin 3)) ∧
      ¬ models (relabelRows (n:=3) branchRows) allTrue := by decide

#print axioms branch_polarity_fixture
#print axioms literal_semantics
#print axioms formula_semantics
#print axioms mixed_signed_fixture
end ETHSharpOuter.SparseDfs.Flower.Polarity



