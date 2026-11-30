import Paper7.DNNFOriginalPublicMemberOriginal
import Paper7.WordMultiTapeFormulaConnectives
import Paper7.WordMultiTapeFormulaAssignment

/-! A bounded Boolean formula scans all slots, then all literal names
in one original clause. Its complement-based universal quantifier
accepts the empty clause's variable set in every bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan

def negate (f : Formula d):=Formula.binary (fun b _=>!b) f (.fixed false)
def every (n : Term d) (f : Formula (d+1)):=negate (.any n (negate f))
theorem neg_value (f : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) : (negate f).value v m= !(f.value v m):=by rw [negate,Formula.binary_value]
theorem every_true (n : Term d) (f : Formula (d+1)) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (every n f).value v m=true ↔ ∀i<n.eval v,f.value (extend v i) m=true:=by
  simp [every,neg_value,Formula.any_value,List.any_eq_false]

def eqSlot (x flag a : Term d) : Formula d:=
  Formula.binary (· && ·) (.bit flag) (every a (let j:=Term.var (Fin.last d)
    Formula.binary (· == ·) (.bit (x.up.plus j)) (.bit ((flag.up.plus (.constant 1)).plus j))))
def inBank (x b a w : Term d) : Formula d:=
  .any w (let slot:=Term.var (Fin.last d)
    eqSlot x.up (b.up.plus (Term.bin .stride slot a.up)) a.up)

theorem slot_observed (x f a : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (eqSlot x f a).value v m=observed m (x.eval v) (f.eval v) (a.eval v):=by
  apply Bool.eq_iff_iff.mpr
  simp only [eqSlot,Formula.binary_value,Bool.and_eq_true,every_true,beq_iff_eq,observed,decide_eq_true_eq]
  simp only [Formula.value,Formula.tree,Expr.value,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  constructor
  · rintro ⟨flag,all_⟩;exact ⟨flag,fun i=>all_ i.val i.isLt⟩
  · rintro ⟨flag,all_⟩;exact ⟨flag,fun i hi=>all_ ⟨i,hi⟩⟩

theorem bank_observed (x b a w : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (inBank x b a w).value v m=(List.range (w.eval v)).any (fun j=>observed m (x.eval v) (location (b.eval v) (a.eval v) j) (a.eval v)):=by
  simp only [inBank,Formula.any_value,slot_observed,Term.lifted,Term.plus,Term.eval,Bin.eval,extend,Fin.lastCases_last,location]

def literalTerm (start a j : Term d):=start.plus (j.times (a.plus (.constant 2)))
theorem lit_index (start a j : Term d) (v : Fin d→ℕ):
    (literalTerm start a j).eval v=start.eval v+j.eval v*(a.eval v+2):=by simp only [literalTerm,Term.plus,Term.eval,Bin.eval,Term.times_value]

def clauseCover (start len_ b a w : Term d) : Formula d:=
  every len_ (let j:=Term.var (Fin.last d)
    inBank (literalTerm start.up a.up j) b.up a.up w.up)

theorem coverage (start len_ b a w : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (clauseCover start len_ b a w).value v m=true ↔
      ∀i<len_.eval v,(List.range (w.eval v)).any (fun j=>observed m (start.eval v+i*(a.eval v+2))
        (location (b.eval v) (a.eval v) j) (a.eval v))=true:=by
  simp only [clauseCover,every_true,bank_observed,lit_index,Term.lifted,Term.eval,extend,Fin.lastCases_last]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.coverage
