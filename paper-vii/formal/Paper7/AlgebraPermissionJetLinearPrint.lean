import Paper7.AlgebraPermissionJetSeedFile

/-! Generate every full-vector linear arithmetic row from the two live
base addresses and the fresh output address. -/
namespace Paper7.PermissionJetLinearPrint
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision CounterCode.Stmt.Emitter
  PermissionJetLinearCells PermissionJetSeedFile

def cellT (add:Bool) (w a b p s:Term h):Family h:=
  let high:=(s.plus ((Term.constant 2).times w)).plus (.constant 4)
  if add then addTemplate w a b p high false else .seq (subTemplate w a b s high) (copyTemplate w (s.plus w) p)
def fullT (add:Bool) (w n a b d:Term h):Family h:=.each n
  (cellT add w.up (regT w.up a.up (.var (Fin.last h))) (regT w.up b.up (.var (Fin.last h)))
    (regT w.up d.up (.var (Fin.last h))) (regT w.up d.up n.up))
theorem printed_cell (add:Bool) (w a b p s:Term h) (v:Fin h→ℕ):
    (cellT add w a b p s).rows v=cell add (w.eval v) (a.eval v) (b.eval v) (p.eval v) (s.eval v):=by
  cases add
  · simp only [cellT,cell,Bool.false_eq_true,if_false,Family.rows,sub_template,copy_template,Term.plus,Term.times_value,Term.eval,Bin.eval]
  · simp only [cellT,cell,if_true,add_template,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem printed (add:Bool) (w n a b d:Term h) (v:Fin h→ℕ):
    (fullT add w n a b d).rows v=PermissionJetLinearCells.full add (w.eval v) (n.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  simp only [fullT,Family.rows,printed_cell,regT,reg,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,
    extend,Fin.lastCases_last,PermissionJetLinearCells.full]
#print axioms printed
end Paper7.PermissionJetLinearPrint
