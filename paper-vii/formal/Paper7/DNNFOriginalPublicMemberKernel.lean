import Paper7.DNNFOriginalPublicMemberRows
import Paper7.WordMultiTapeTemplateRecords

/-! The complete original literal/bag lookup is a fixed nested
arithmetic template. Neither its number of slots nor any slot's
operand addresses are hardwired in the physical printer. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open WordSimulation WordSimulation.MultiTape Interpreter BagScan CounterCode.Stmt.Emitter

def matchTemplate (x f t a : Term k) : Family k:=
  .seq (.gate f f t (Flat.mask (fun b _=>b)))
    (.each a (let j:=Term.var (Fin.last k)
      let next:=t.up.plus (.constant 1)
      .seq (.gate (x.up.plus j) ((f.up.plus (.constant 1)).plus j) next (Flat.mask (· == ·)))
        (.gate t.up next t.up (Flat.mask (· && ·)))))

theorem match_list (x f t a : ℕ) : matchRows x f t a=
    [Compare.gate f f t (fun b _=>b)]++(List.range a).flatMap (fun j=>digits (x+j) (f+1+j) t):=by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [matchRows,ih,List.range_succ]

theorem match_template (x f t a : Term k) (v : Fin k→ℕ) :
    (matchTemplate x f t a).rows v=matchRows (x.eval v) (f.eval v) (t.eval v) (a.eval v):=by
  rw [match_list]
  simp only [matchTemplate,Family.rows,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

def memberTemplate (x b t a w : Term k) : Family k:=
  .seq (.gate t t t (Flat.mask (fun _ _=>false)))
    (.each w (let j:=Term.var (Fin.last k)
      let flag:=b.up.plus (Term.bin .stride j a.up)
      let tmp:=t.up.plus (.constant 1)
      .seq (matchTemplate x.up flag tmp a.up) (.gate t.up tmp t.up (Flat.mask (· || ·)))))

theorem member_list (x b t a w : ℕ) : memberRows x b t a w=
    [Compare.gate t t t (fun _ _=>false)]++(List.range w).flatMap (fun j=>matchRows x (location b a j) (t+1) a++[remember t]):=by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [memberRows,ih,List.range_succ]

theorem member_template (x b t a w : Term k) (v : Fin k→ℕ) :
    (memberTemplate x b t a w).rows v=memberRows (x.eval v) (b.eval v) (t.eval v) (a.eval v) (w.eval v):=by
  rw [member_list]
  simp only [memberTemplate,Family.rows,match_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.member_template
