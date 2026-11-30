import Paper7.AlgebraPermissionDivisionSweep

/-! A fixed finite family prints all real addresses and all Boolean
long-division rows using the public width and byte offsets. -/
namespace Paper7.PermissionDivisionPrinter
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionBits PermissionDivisionPhase PermissionDivisionSweep

def selT (w d:Term k):=(d.plus w).plus (.constant 1)
def subT (w d:Term k):=((selT w d).plus (.constant 4)).plus w
def tempT (w d:Term k):=(subT w d).plus ((Term.constant 2).times w)
def quoT (w d:Term k):=(tempT w d).plus (.constant 4)
def remT (w d:Term k):=(subT w d).plus w
def baseT (w d i:Term k):=d.plus ((((Term.constant 5).times w).plus (.constant 10)).times i)
def qT (w d i:Term k):=quoT w (baseT w d i)
def rT (w d i:Term k):=remT w (baseT w d i)

def phaseT (w b x q r d:Term k):Family k:=
  .seq (pushT w r x d) (.seq (PermissionDivisionSelect.block w d b (selT w d))
    (.seq (subTemplate w d ((selT w d).plus (.constant 4)) (subT w d) (tempT w d))
      (pushT w q ((selT w d).plus (.constant 3)) (quoT w d))))

theorem phase_print (w b x q r d:Term k) (v:Fin k→ℕ):
    (phaseT w b x q r d).rows v=code_ (w.eval v) (b.eval v) (x.eval v) (q.eval v) (r.eval v) (d.eval v):=by
  simp only [phaseT,Family.rows,push_template,PermissionDivisionSelect.printed,sub_template,Term.plus,Term.eval,Bin.eval,
    selT,subT,tempT,quoT,Term.times_value,code_,sel,sub,temp,quo,PermissionDivisionSelect.dest,
    PermissionDivisionSelect.mark,List.append_assoc]

theorem range_ (w b d n a:ℕ):(List.range n).flatMap (fun i=>code_ w b (a+(n-(i+1)))
    (qslot w d i) (rslot w d i) (base w d (i+1)))=stages w b d n a:=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.sub_self,Nat.add_zero,stages,←ih (a+1)]
    congr 1
    apply List.flatMap_congr;intro i mem
    have hi:=List.mem_range.mp mem
    rw [show a+(n+1-(i+1))=a+1+(n-(i+1)) by omega]

def body (w a b d:Term k):Family (k+1):=
  let i:Term (k+1):=.var (Fin.last k)
  phaseT w.up b.up (a.up.plus (w.up.minus (i.plus (.constant 1)))) (qT w.up d.up i) (rT w.up d.up i)
    (baseT w.up d.up (i.plus (.constant 1)))

def emitter (w a b d:Term k):Family k:=
  .seq (zeroTemplate w (rT w d (.constant 0))) (.seq (zeroTemplate w (qT w d (.constant 0))) (.each w (body w a b d)))

theorem printed (w a b d:Term k) (v:Fin k→ℕ):(emitter w a b d).rows v=
    PermissionDivisionSweep.rows_ (w.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  simp only [emitter,Family.rows,zero_template,body,phase_print,qT,rT,baseT,quoT,remT,tempT,subT,selT,Term.times_value,
    Term.plus,Term.minus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,
    PermissionDivisionSweep.rows_,start,List.append_assoc]
  congr 2
  exact range_ ..

#print axioms printed
end Paper7.PermissionDivisionPrinter
