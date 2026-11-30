import Paper7.CreationOrderIndicator
import Paper7.FinitePrecisionPromiseDecision

/-! The finite image at the creation width is tested using the reduced Smith
matrix. Each accepted word tuple contributes exactly its canonical row. -/

namespace Paper7.CreationOrder

open Finset FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
open scoped BigOperators

variable {S:Type*} [Fintype S] [DecidableEq S]

def matrixApply {c:ℕ} (M:S→S→Word c) (f:S→Word c) (i:S) : Word c := ∑j,M i j*f j

def accepted (c:ℕ) (d:S→ℕ) (M:S→S→Word c) : Finset (S→Word c) :=
  univ.filter fun f=>∀i,2^(min (d i) c) ∣ (matrixApply M f i).val

noncomputable def entries {A:Order S} (t:Coordinates A.toSubmodule) (c:ℕ) (i j:S) : Word c :=
  wordMap t.change.toLinearMap c (Pi.single j 1) i

theorem matrix_correct {A:Order S} (t:Coordinates A.toSubmodule) (c:ℕ) (f:S→Word c) :
    matrixApply (entries t c) f=wordMap t.change.toLinearMap c f := by
  classical
  let U:=wordMap t.change.toLinearMap c
  have reconstruct : (∑j:S,f j • (Pi.single j 1 : S→Word c))=f := by
    funext i;simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq,Pi.smul_apply]
  calc
    _ = U (∑j:S,f j • (Pi.single j 1:S→Word c)) := by
      funext i
      simp only [U,matrixApply,entries,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = _ := congrArg U reconstruct

theorem actual_image {A:Order S} (t:Coordinates A.toSubmodule) (c:ℕ) (f:S→Word c) :
    f∈accepted c t.depth (entries t c) ↔ Represents A c f := by
  simp only [accepted,mem_filter,mem_univ,true_and,matrix_correct,←coordinate_image]
  constructor
  · rintro ⟨v,hv,ev⟩
    exact ⟨v,(t.membership _).mpr hv,fun s=>congrFun ev s⟩
  · rintro ⟨v,hv,ev⟩
    exact ⟨v,(t.membership _).mp hv,funext ev⟩

omit [Fintype S] [DecidableEq S] in
theorem canonical_injective (c:ℕ) : Function.Injective (digit (S:=S) (c:=c)) := by
  intro f g he
  funext x
  have e:=congrArg (reduce c) (congrFun he x)
  simpa [digit] using e

open scoped Classical in
/-- The generator table has precisely the reduced image cardinality. The
enumerator tests at most the displayed number of distinct assignments. -/
theorem table_size {c:ℕ} (d:S→ℕ) (M:S→S→Word c) :
    ((accepted c d M).image digit).card=(accepted c d M).card ∧
    (accepted c d M).card≤2^(c*Fintype.card S) := by
  classical
  refine ⟨card_image_of_injective _ (canonical_injective c),?_⟩
  have h := card_le_univ (accepted c d M)
  simpa only [Fintype.card_fun,ZMod.card,pow_mul] using h

open scoped Classical in
theorem table_generates {A:Order S} (t:Coordinates A.toSubmodule) (c:ℕ) :
    K A c=Algebra.adjoin Base ((A:Set (S→Base)) ∪ ↑((accepted c t.depth (entries t c)).image digit)) := by
  classical
  have q : quotients 0 A = (A:Set (S→Base)) := by
    ext v
    have e:scale 0 v=v := by funext s;simp [scale]
    change scale 0 v∈A ↔ v∈A
    rw [e]
  have sec : sections A (universal c 0) = ↑((accepted c t.depth (entries t c)).image digit) := by
    ext v
    constructor
    · rintro ⟨f,_,hf,rfl⟩
      exact mem_image.mpr ⟨f,(actual_image t c f).mpr hf,rfl⟩
    · intro hv
      obtain ⟨f,hf,rfl⟩:=mem_image.mp hv
      exact ⟨f,True.intro,(actual_image t c f).mp hf,rfl⟩
  unfold K joint
  change Algebra.adjoin Base (quotients 0 A ∪ sections A (universal c 0))=_
  rw [q,sec]

#print axioms actual_image
#print axioms table_size
#print axioms table_generates

end Paper7.CreationOrder
