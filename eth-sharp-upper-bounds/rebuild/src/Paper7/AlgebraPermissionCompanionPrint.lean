import Paper7.AlgebraPermissionCompanionStates

/-! Native generation of all companion cells uses rectangular loops.
Only the defining polynomial's original coefficient addresses and
the public word dimensions enter the fixed printer. -/
namespace Paper7.PermissionCompanionPrint
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionCompanionCell PermissionCompanionLayout

theorem list_eq {I J:Type} (l:List I) (f g:I→List J) (eq:∀i∈l,f i=g i):l.flatMap f=l.flatMap g:=by
  induction l with
  | nil=>rfl
  | cons j l ih=>simp only [List.flatMap_cons];rw [eq j List.mem_cons_self,ih (fun i hi=>eq i (List.mem_cons_of_mem _ hi))]

theorem rect (a b:ℕ):(List.range a).flatMap (fun i=>(List.range b).map (fun j=>i*b+j))=List.range (a*b):=by
  induction a with
  | zero=>simp
  | succ a ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul,List.range_add]

theorem schedule (w n u z count:ℕ):states w n u z (count*(n+1))=zeroRows w z++
    (List.range count).flatMap (fun r=>(List.range (n+1)).flatMap (stage w n u z r)):=by
  unfold states
  rw [←rect count (n+1),List.flatMap_assoc];congr 1
  apply congrArg (fun f=>(List.range count).flatMap f);funext r
  rw [List.flatMap_map];apply list_eq;intro k hk
  exact at_ _ _ _ _ _ _ (List.mem_range.mp hk)

def baseT (w z t:Term h):Term h:=(z.plus w).plus ((gapT w).times t)
def outputT (w z t:Term h):Term h:=outT w (baseT w z t)
def seedT (w z d:Term h) (bit:Bool):Family h:=
  let p:=outT w d
  addTemplate w z z p ((p.plus w).plus (.constant 4)) bit
def stageT (w n u z r k:Term h):Family h:=
  let e:=n.plus (.constant 1)
  let d:=baseT w z ((r.times e).plus k)
  let old:=(r.minus (.constant 1)).times e
  let top:=outputT w z (old.plus n)
  let coeff:=u.plus (w.times k)
  .branch r (.constant 0) (.branch k (.constant 0) (seedT w z d true) (seedT w z d false))
    (.branch k (.constant 0) (rowsT w top coeff z d)
      (rowsT w top coeff (outputT w z (old.plus (k.minus (.constant 1)))) d))
def groupT (w n u z r:Term h):Family h:=
  .each (n.plus (.constant 1)) (stageT w.up n.up u.up z.up r.up (.var (Fin.last h)))
def tableT (w n u z count:Term h):Family h:=
  .seq (zeroTemplate w z) (.each count (groupT w.up n.up u.up z.up (.var (Fin.last h))))

theorem printed_stage (w n u z r k:Term h) (v:Fin h→ℕ):
    (stageT w n u z r k).rows v=stage (w.eval v) (n.eval v) (u.eval v) (z.eval v) (r.eval v) (k.eval v):=by
  simp only [stageT,Family.rows,seedT,add_template,printed,outputT,baseT,midT,outT,gapT,acc_term,Term.plus,Term.minus,
    Term.eval,Bin.eval,Term.times_value,stage,seedRows,PermissionCompanionCell.result,base,output,middle,gap]
  split_ifs <;> simp_all

theorem printed_table (w n u z count:Term h) (v:Fin h→ℕ):
    (tableT w n u z count).rows v=states (w.eval v) (n.eval v) (u.eval v) (z.eval v) (count.eval v*(n.eval v+1)):=by
  rw [schedule];simp only [tableT,groupT,Family.rows,zero_template,printed_stage,Term.lifted,Term.plus,Term.eval,Bin.eval,
    extend,Fin.lastCases_last]

#print axioms schedule
#print axioms printed_table
end Paper7.PermissionCompanionPrint
