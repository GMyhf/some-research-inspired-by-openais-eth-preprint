import Paper7.DNNFOriginalPublicRawNames

/-! A fixed row formula reads the chosen field across consecutive
source records. Its one-hot index consists of actual earlier RAM bits.
Both the public stride and the record count are runtime inputs. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula Origins

def choice (n mark data stride : Term d) : Formula d:=
  let j:Term (d+1):=.var (Fin.last d)
  .any n (.binary (· && ·) (.bit (mark.up.plus j)) (.bit (data.up.plus (j.times stride.up))))

theorem choice_reads (n mark data stride : Term d) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst : ℕ)
    (key : Option ℕ) (f : ℕ→Bool) (atMark : ∀j<n.eval v,mark.eval v+j<dst ∧ mem (mark.eval v+j:ℕ)=decide (key=some j))
    (atData : ∀j<n.eval v,data.eval v+j*stride.eval v<dst ∧ mem (data.eval v+j*stride.eval v:ℕ)=f j) :
    (choice n mark data stride).Yields v mem dst (key.elim false (fun k=>decide (k<n.eval v) && f k)):=by
  rw [←one_lookup]
  apply Operand.any_results
  intro j hj
  apply Operand.binary_results
  · apply bit_yields
    · simpa only [Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] using (atMark j hj).1
    · simpa only [Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] using (atMark j hj).2
  · apply bit_yields
    · simpa only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] using (atData j hj).1
    · simpa only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] using (atData j hj).2

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.choice_reads
