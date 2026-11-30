import Paper7.CircuitBlocksD2CandidateFiles
import Paper7.CircuitBlocksD2OriginalRing

/-! A public local-height input has one delimited unary field per original
vertex, including isolated vertices and zero bounds. The budget is added
on the ordinary file machine from these fields and the measured edge count. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def fields : {n:ℕ}→(Fin n→ℕ)→Word
  | 0,_=>[]
  | n+1,b=>tally (b 0)++false::fields (fun i:Fin n=>b i.succ)
def keep (b:Bool):Word:=if b then [true] else []
theorem kept (n:ℕ):(tally n).flatMap keep=tally n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (true::tally n).flatMap keep=true::tally n
    change true::(tally n).flatMap keep=true::tally n
    rw [ih]
theorem total (b:Fin n→ℕ):(fields b).flatMap keep=tally (∑i,b i):=by
  induction n with
  | zero=>simp only [fields,List.flatMap_nil,Finset.univ_eq_empty,Finset.sum_empty,tally,List.replicate_zero]
  | succ n ih=>
    rw [fields,List.flatMap_append,kept,List.flatMap_cons]
    change tally (b 0)++(fields (fun i:Fin n=>b i.succ)).flatMap keep=_
    rw [ih,Fin.sum_univ_succ]
    exact (List.replicate_add ..).symm
structure Given where
  g:Data
  archive:Word
  bounds:Fin (g.V+g.H)→ℕ
def params_ (j:Given):Fin 3→ℕ:=![j.g.E,j.g.V,j.g.H]
def source (j:Given):Word:=Files.pair (tuple (params_ j)) (Files.pair (fields j.bounds) (Files.pair j.g.raw j.archive))
def budget (j:Given):=j.g.E+∑i,j.bounds i+2
def item (j:Given):Batch.Measured.Source:=⟨budget j,j.g.E,j.g.V,j.g.H,Files.pair j.g.raw j.archive⟩
theorem read_ (i:Fin 3):Prints source (fun j=>tally (params_ j i)):=(copy source).first.then_ (tuple_field params_ i)
theorem sum_file:Prints source (fun j=>tally (∑i,j.bounds i)):=by
  apply ((copy source).second.first.then_ (substitute (fun j:Given=>fields j.bounds) keep)).congr
  intro j;exact total j.bounds
theorem budget_file:Prints source (fun j=>tally (budget j)):=by
  have plus:Prints source (fun j=>tally (j.g.E+∑i,j.bounds i)):=
    ((read_ 0).append sum_file).congr (fun _=>(List.replicate_add ..).symm)
  exact plus.successor.successor
theorem prepared:Prints source (Batch.Measured.bare∘item):=by
  have old:Prints source (fun j=>Files.pair j.g.raw j.archive):=(copy source).second.second
  apply Files.frame source (by decide:5≤252) (Batch.Measured.params_∘item) (fun j=>Files.pair j.g.raw j.archive)
  · intro i;fin_cases i
    · exact budget_file
    · exact read_ 0
    · exact read_ 1
    · exact read_ 2
    · exact old.length_
  · exact old

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.budget_file
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.prepared

