import Paper7.NativeAlgebraD2Original
import Paper7.NativeRationalFullResult
import Paper7.NativeRationalBudgetOriginalFile
import Paper7.NativeRationalUnknownRate
import Paper7.CircuitBlocksD2DegreeFile

/-! Known-height rational D6a inputs contain the original graph and local
program archive, one height for each vertex, and the public bound on the
reduced result. The original local input does not depend on the latter
bound; the same original program can be used when it is computed later. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped BigOperators

structure Given where
  g:Data
  bounds:Fin (g.V+g.H)→ℕ
  archive:Files.Word
  B:ℕ

def Given.count (x:Given):=x.g.V+x.g.H
def Given.H (x:Given):=∑i,x.bounds i
def Given.P (x:Given):=NativeRationalOutputFile.precision x.B x.H
def Given.budget (x:Given):=x.g.E+x.count*x.P+1
def Given.params (x:Given):Fin 3→ℕ:=![x.g.E,x.g.V,x.g.H]
def Given.base (x:Given):Files.Word:=pair (tuple x.params) (pair (Heights.fields x.bounds) (pair x.g.raw x.archive))
def Given.source (x:Given):Files.Word:=pair (tally x.B) x.base
def Given.coreSize (x:Given):=x.g.E+x.count+x.H+x.g.raw.length+x.archive.length
def Given.main (x:Given):=x.B+x.coreSize
def Given.task (x:Given):=container x.budget x.g x.source
def Given.request (x:Given):Files.Word:=Batch.Measured.bare x.task

theorem base_param (i:Fin 3):Prints Given.base (fun x=>tally (x.params i)):=
  (copy Given.base).first.then_ (tuple_field Given.params i)

theorem base_heights:Prints Given.base (fun x=>tally x.H):=by
  apply ((copy Given.base).second.first.then_ (substitute (fun x:Given=>Heights.fields x.bounds) Heights.keep)).congr
  exact fun x=>Heights.total x.bounds

def Given.env (x:Given):Fin 5→ℕ:=![x.g.E,x.g.V,x.g.H,x.B,x.H]

theorem env_field (j:Fin 5):Prints Given.source (fun x=>tally (x.env j)):=by
  fin_cases j
  · exact (copy Given.source).second.then_ (base_param 0)
  · exact (copy Given.source).second.then_ (base_param 1)
  · exact (copy Given.source).second.then_ (base_param 2)
  · exact (copy Given.source).first
  · exact (copy Given.source).second.then_ base_heights

def Pterm:Term 5:=((Term.constant 2).times ((Term.var 3).plus (.var 4))).plus (.constant 3)
def budgetT:Term 5:=((Term.var 0).plus (((Term.var 1).plus (.var 2)).times Pterm)).plus (.constant 1)
def crtT:Term 5:=let y:=budgetT.plus (.constant 2)
  let a:=((Term.constant 16).times (y.times y)).plus (.constant 1);(a.times a).plus (.constant 1)

theorem dimensions:
    Prints Given.source (fun x=>tally x.P) ∧ Prints Given.source (fun x=>tally x.budget) ∧
    Prints Given.source (fun x=>tally (NativeIntegerCRT.width x.budget)):=by
  have run_:=term Given.source (by decide:5≤252) Given.env env_field
  refine ⟨(run_ Pterm).congr ?_,(run_ budgetT).congr ?_,(run_ crtT).congr ?_⟩
  all_goals intro x;apply congrArg tally
  all_goals simp only [Pterm,budgetT,crtT,Term.plus,Term.times_value,Term.eval,Bin.eval,Given.env,Matrix.cons_val]
  · rfl
  · rfl
  · unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap Given.budget Given.count Given.P NativeRationalOutputFile.precision
    rw [pow_two,pow_two]

theorem prepared:Prints Given.source Given.request:=by
  have graph:Prints Given.source (fun x=>x.g.raw):=(copy Given.source).second.second.second.first
  have raw:Prints Given.source (fun x=>x.task.raw):=graph.both (copy Given.source)
  apply frame Given.source (by decide:5≤252) (fun x=>Batch.Measured.params_ x.task) _ _ raw
  intro j;fin_cases j
  · exact dimensions.2.1
  · exact env_field 0
  · exact env_field 1
  · exact env_field 2
  · exact raw.length_

theorem base_size:Small Given.coreSize (fun x=>x.base.length):=by
  have n:=Small.same Given.coreSize
  have par (j:Fin 3):Small Given.coreSize (fun x=>x.params j):=n.of_le (fun x=>by fin_cases j <;>dsimp [Given.params,Given.coreSize,Given.count] <;>omega)
  have count:Small Given.coreSize Given.count:=n.of_le (fun x=>by unfold Given.coreSize;omega)
  have H:Small Given.coreSize Given.H:=n.of_le (fun x=>by unfold Given.coreSize;omega)
  have hs:Small Given.coreSize (fun x=>(Heights.fields x.bounds).length):=by
    simp only [NativeAlgebraD2.height_length];exact count.add H
  have gr:Small Given.coreSize (fun x=>x.g.raw.length):=n.of_le (fun x=>by unfold Given.coreSize;omega)
  have ar:Small Given.coreSize (fun x=>x.archive.length):=n.of_le (fun x=>by unfold Given.coreSize;omega)
  exact (Small.tuple par).pair (hs.pair (gr.pair ar))

theorem source_size:Small Given.main (fun x=>x.source.length):=by
  have n:=Small.same Given.main
  have b:Small Given.main (fun x=>(tally x.B).length):=by
    simp only [tally,List.length_replicate];exact n.of_le (fun x=>by unfold Given.main;omega)
  obtain ⟨A,e,H⟩:=base_size
  have core:Small Given.main (fun x=>x.base.length):=⟨A,e,fun x=>(H x).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.le_add_left _ _) 1) e))⟩
  exact b.pair core

theorem request_size:Small Given.main (fun x=>x.request.length):=source_size.written prepared

theorem sizes:Small Given.main Given.P ∧ Small Given.main (fun x=>NativeIntegerCRT.width x.budget):=by
  simpa only [tally,List.length_replicate] using And.intro (source_size.written dimensions.1) (source_size.written dimensions.2.2)

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.prepared
