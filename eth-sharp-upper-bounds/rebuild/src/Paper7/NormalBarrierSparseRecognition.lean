import Paper7.NormalBarrierSparseRecovery
import Paper7.NormalBarrierDegreeRecognition

/-! Fixed sparsity has a one-input complement certificate after a total,
bounded-round learner. Its correctness never assumes the promise on an
input that the verifier accepts. -/

namespace Paper7.NormalBarrier.SparseRecognition
variable {V : Type*} [Fintype V] [DecidableEq V]

def lowTerms (t : ℕ) (f : Finset V→F) : Prop := (supportOf (anf f)).card≤t

theorem guarded_support (c : Finset V→F) : guarded (supportOf c) c=c := by
  funext U
  by_cases h:c U=0 <;> simp [guarded,supportOf,h]

theorem moment_canonical (f : Finset V→F) (D : Finset V) :
    moment (supportOf (anf f)) (anf f) D=f Dᶜ := by
  have eq:=opposite_eval (supportOf (anf f)) (anf f) Dᶜ
  rw [guarded_support,DegreeRecognition.involution,compl_compl] at eq
  exact eq.symm

variable {w : ℕ}

def learn (t : ℕ) (f : Support w→F) : List (Support w×F) :=
  recover t t (fun D=>f Dᶜ)

def predict (t : ℕ) (f : Support w→F) (X : Support w) : F :=
  listValue (learn t f) Xᶜ

theorem canonical_predict (t : ℕ) (f : Support w→F) :
    anf (predict t f)=coefficients (learn t f) := by
  have eq:anf (coefficients (learn t f))=predict t f:=funext (coefficient_eval (learn t f))
  rw [←eq,DegreeRecognition.involution]

theorem predict_sparse (t : ℕ) (f : Support w→F) : lowTerms t (predict t f) := by
  rw [lowTerms,canonical_predict]
  exact (candidate_bound (learn t f)).trans (length_bound ..)

theorem predict_correct (t : ℕ) (f : Support w→F) (low : lowTerms t f) (X : Support w) :
    predict t f X=f X := by
  have source:(fun D=>f Dᶜ)=moment (supportOf (anf f)) (anf f):=
    funext (fun D=>(moment_canonical f D).symm)
  have exactValues:=recover_value t t (supportOf (anf f)) (anf f)
    (fun A hA=>(Finset.mem_filter.mp hA).2) low low
  unfold predict learn
  rw [source,exactValues,moment_canonical,compl_compl]

theorem certificate (t : ℕ) (f : Support w→F) :
    ¬lowTerms t f ↔ ∃X,predict t f X≠f X := by
  constructor
  · intro high
    by_contra! equal
    exact high ((funext equal : predict t f=f) ▸ predict_sparse t f)
  · rintro ⟨X,diff⟩ low
    exact diff (predict_correct t f low X)

def verify (t : ℕ) (f : Support w→F) (X : Support w) : Bool :=
  decide (predict t f X≠f X)

theorem verified (t : ℕ) (f : Support w→F) :
    (∃X,verify t f X=true) ↔ ¬lowTerms t f := by
  simp only [verify,decide_eq_true_eq,certificate]

#print axioms predict_sparse
#print axioms predict_correct
#print axioms certificate
#print axioms verified
end Paper7.NormalBarrier.SparseRecognition
