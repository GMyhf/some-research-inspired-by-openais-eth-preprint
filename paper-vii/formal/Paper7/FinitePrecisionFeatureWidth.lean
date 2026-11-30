import Paper7.FinitePrecisionFeatureContexts

/-! The size of every union is counted in a materialized row and the
actual maximum width agrees with the support/context definition. -/

namespace Paper7.FeaturePass

open SharedCircuit FeatureContexts
open scoped BigOperators

variable {B : Type} [Fintype B] [DecidableEq B]

def readPair (c o : Bool) : Access ℕ :=
  (Access.read c).bind fun x=>(Access.read o).bind fun y=>Access.pure (if x||y then 1 else 0)

/-- The scan streams its integer subtotal. Only the two bit-array reads
per coordinate contribute to its bit-entry metric. -/
def measure {n : ℕ} (F : PairBits B n) (C : Bits B n) : Access ℕ :=
  let t (i : Fin n) (b:B) := readPair (C i b) (F.overlap i b)
  ⟨Finset.univ.sup (fun i : Fin n=>∑b,(t i b).value),∑i,∑b,(t i b).touches⟩

def computeWidth {n : ℕ} (p : Program (Gate B) n) : Access ℕ :=
  (prepare p).bind fun t=>measure t.1 t.2

theorem width_algorithm {n : ℕ} (p : Program (Gate B) n) :
    (computeWidth p).value=width p ∧ (computeWidth p).touches≤17*Fintype.card B*n := by
  let F := (prepare p).value.1
  let C := (prepare p).value.2
  have hp := prepare_correct p
  have cnt (i : Fin n) : (∑b : B,(readPair (C i b) (F.overlap i b)).value)=
      (emptyContexts p i ∪ overlaps p i).card := by
    have hh (b:B) : (readPair (C i b) (F.overlap i b)).value=
        if b∈emptyContexts p i∪overlaps p i then 1 else 0 := by
      simp [readPair,Access.read,Access.bind,Access.pure,C,F,hp.2,hp.1.2]
    simp only [hh,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
  constructor
  · change Finset.univ.sup (fun i=>∑b,(readPair (C i b) (F.overlap i b)).value)=_
    simp only [cnt,width]
  · have hm : (measure F C).touches=n*(Fintype.card B*2) := by simp [measure,readPair,Access.bind,Access.read,Access.pure]
    have h := prepare_bound p
    change (prepare p).touches+(measure F C).touches≤_
    rw [hm];nlinarith

#print axioms width_algorithm

end Paper7.FeaturePass
