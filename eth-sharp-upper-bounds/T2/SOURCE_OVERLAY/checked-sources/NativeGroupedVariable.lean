import NativeBlockGroupWidth
import VariableLocalCall

/-! Right grouped callback: decode all block masks in their canonical
concatenation, then consume that exact order's supplied variable-incidence
rows, including isolated declarations. Invalid payload produces zero. -/
noncomputable section
namespace SharpETH.Compact.NativeGroupedVariable
open Paper7 NativeDfsControl.Files
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeBlockGroup

structure Job where
  g : Group true
  n : Nat
  v : Fin g.totalWidth → Fin n
  p : Nat
  ell : Nat

def Job.valid (a : Job) := a.g.result.headD false
def Job.mask (a : Job) := if a.valid then a.g.result.tail else List.replicate a.g.totalWidth false

theorem mask_width (a : Job) : a.mask.length=a.g.totalWidth := by
  unfold Job.mask
  split
  · exact accepted a.g ‹a.valid=true›
  · simp

def Job.chosen (a : Job) : Finset (Fin a.g.totalWidth) :=
  Finset.univ.filter (fun i => a.mask[i.val]?.getD false)

def Job.task (a : Job) : VariableLocalCall.Input :=
  ⟨a.g.totalWidth,a.n,a.v,a.chosen,a.p,a.ell⟩

theorem literal_mask (a : Job) : a.task.key=a.mask := by
  apply List.ext_getElem
  · rw [VariableLocalCall.Input.key,List.length_ofFn,mask_width]
    rfl
  · intro i hi hj
    have hs : i<a.g.totalWidth := by
      rw [VariableLocalCall.Input.key,List.length_ofFn] at hi
      exact hi
    simp only [VariableLocalCall.Input.key,List.getElem_ofFn,Job.task,Job.chosen,
      Finset.mem_filter,Finset.mem_univ,true_and,Option.getD]
    rw [List.getElem?_eq_getElem hj]
    cases a.mask[i] <;> rfl

def Job.bank (a : Job) := (MonomialScan.query (VariableLocalCall.fibers a.v) ∅).bank

theorem bank_eq (a : Job) : a.task.query.bank=a.bank :=
  MonomialScan.bank_independent_support _ _ _

def Job.source (a : Job) :=
  pair a.g.source (pair (tally a.g.totalWidth)
    (pair a.bank (pair (tally a.p) (tally a.ell))))
def Job.stage (a : Job) := pair a.g.result a.source
def Job.zero (a : Job) := List.replicate (a.p*a.ell) false
def Job.out (a : Job) := if a.valid then a.task.out else a.zero

theorem tag_split (a : Job) : a.g.result=a.valid::a.g.result.tail := by
  change a.g.result=(a.g.result.headD false)::a.g.result.tail
  unfold Group.result
  split <;> rfl

theorem framed : Computes Job.source Job.stage := by
  have decode : Computes Job.source (fun a=>a.g.result) :=
    (copy Job.source).first.computes.then_ ((decoded true).reindex Job.g)
  exact decode.concurrent

theorem fold_ : Prints Job.stage Job.out := by
  let src := copy Job.stage
  have pre : Prints Job.stage (fun a=>a.valid::a.g.result.tail) :=
    src.first.congr tag_split
  have flag : Prints Job.stage (fun a=>[a.valid]) := pre.then_
    (NativeDfsLeaf.MaskFile.takeBit Job.valid (fun a=>a.g.result.tail))
  have payload := pre.then_ (dropOne Job.valid (fun a=>a.g.result.tail))
  have w : Prints Job.stage (fun a=>tally a.g.totalWidth) := src.second.second.first
  have padWidth := w.then_ (substitute (fun a : Job=>tally a.g.totalWidth) (fun _=>[false]))
  have zeroMask : Prints Job.stage (fun a=>List.replicate a.g.totalWidth false) := by
    apply padWidth.congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate]
  have mask : Prints Job.stage (fun a=>a.task.key) :=
    (NativeDfsLeaf.MaskFile.choose flag payload zeroMask).congr (fun a=>(literal_mask a).symm)
  have bank : Prints Job.stage (fun a=>a.task.query.bank) :=
    src.second.second.second.first.congr (fun a=>(bank_eq a).symm)
  let prec := src.second.second.second.second
  have prep : Prints Job.stage (fun a=>a.task.source) :=
    (mask.both bank).both prec
  have local_ := prep.then_ (VariableLocalCall.printed.reindex Job.task)
  let lens : Job→Fin 2→Nat := fun a=>![a.p,a.ell]
  have fields (i : Fin 2) : Prints Job.stage (fun a=>tally (lens a i)) := by
    fin_cases i
    · exact prec.first
    · exact prec.second
  have size : Prints Job.stage (fun a=>tally (a.p*a.ell)) := by
    apply (term Job.stage (by decide:2≤252) lens fields ((Term.var 0).times (.var 1))).congr
    intro a
    rw [Term.times_value]
    rfl
  have zero : Prints Job.stage Job.zero := by
    apply (size.then_ (substitute (fun a : Job=>tally (a.p*a.ell)) (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate,Job.zero]
  exact NativeDfsLeaf.MaskFile.choose flag local_ zero

theorem executed : Computes Job.source Job.out := framed.then_ fold_.computes

#print axioms literal_mask
#print axioms fold_
#print axioms executed
end SharpETH.Compact.NativeGroupedVariable
