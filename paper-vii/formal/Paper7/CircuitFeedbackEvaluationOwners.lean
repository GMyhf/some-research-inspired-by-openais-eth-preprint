import Paper7.CircuitFeedbackEvaluationLabels

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def firstIn (f:ℕ→ℕ→Bool) (i j:ℕ):Bool:=f i j && !(List.range j).any (f i)
theorem first_label (p:Graph w g) (X:Cut w g) (s b:Signal w g):
    firstIn (nameConnection p X) (addr s) (addr b)=decide (label p X s=some b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [firstIn,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_range,decide_eq_true_eq,numbered_cell,label_test]
  constructor
  · rintro ⟨linked,all_⟩;refine ⟨linked,fun q smaller=>?_⟩
    have res:=all_ (addr q) smaller;rw [numbered_cell] at res;exact Bool.eq_false_iff.mpr res
  · rintro ⟨linked,all_⟩;refine ⟨linked,?_⟩;intro j smaller
    let q:=unrank (w:=w) (g:=g) ⟨j,smaller.trans (addr_lt b)⟩
    have eq:addr q=j:=addr_unrank _;rw [←eq,numbered_cell,all_ q (eq ▸ smaller)];decide

def firstFlag (U C I J:Term k):Formula k:=
  binary (fun yes earlier=>yes && !earlier) (cell C U I J) (Formula.any J (cell C.up U.up I.up (last k)))
def owners (U C D:Term k):Family k:=storeGrid U U D (firstFlag U.up.up C.up.up (line k) (col k))
theorem first_value (U C I J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (f:ℕ→ℕ→Bool)
    (i:I.eval v<U.eval v) (j:J.eval v<U.eval v) (fit:C.eval v+U.eval v*U.eval v≤D) (seen:Board m (C.eval v) (U.eval v) (U.eval v) f):
    (firstFlag U C I J).Yields v m D (firstIn f (I.eval v) (J.eval v)):=by
  apply binary_results
  · exact at_cell C U I J v m D _ _ _ _ _ f rfl rfl rfl rfl i j fit seen
  · apply any_results;intro x hx;let e:=CounterCode.Stmt.Emitter.extend v x
    exact at_cell C.up U.up I.up (last k) e m D _ _ _ _ _ f (Term.lifted ..) (Term.lifted ..) (Term.lifted ..) (last_value ..) i (hx.trans j) fit seen

theorem identified (U C D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool)
    (fit:C.eval v+U.eval v*U.eval v≤D.eval v) (seen:Board m (C.eval v) (U.eval v) (U.eval v) f):
    Frames m (D.eval v) (U.eval v) (U.eval v) (firstIn f) (rows 0 m ((owners U C D).rows v)):=by
  apply stored_grid;intro i hi j hj;let e:=inside v i j
  simpa only [e,twice,li,co] using first_value U.up.up C.up.up (line k) (col k) e m (D.eval v) f
    (by simpa only [e,li,twice] using hi) (by simpa only [e,co,twice] using hj)
    (by simpa only [e,twice] using fit) (by simpa only [e,twice] using seen)

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.first_label
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.identified

