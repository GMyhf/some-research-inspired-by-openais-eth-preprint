import Paper7.DegreeThreeCompilerInput
import Paper7.DegreeThreeFiniteBatch

/-! Each original owner is recovered by scanning its actual one-hot
row. The whole chronological request stream is printed by one ordinary
batch controller, including an empty formula. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Compiler
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

def count (p:Input):ℕ:=p.m*3
def owner (p:Input) (i:Fin (count p)):Fin p.n:=
  p.T.owner (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem count_file:Numbers.N raw count:=mul (copy raw).computes.second.first (const raw 3)

theorem request_file:Computes (key raw (n:=count)) (fun z=>chunk (request z.1 z.2)):=by
  let s:=key raw (n:=count)
  have root:Computes s (raw∘Sigma.fst):=(copy s).computes.first
  have n:Numbers.N s (fun z:Item count=>z.1.n):=root.first
  have row:=ordinal raw count
  let f:=fun z:Item count=>owner z.1
  have bank:Computes s (fun z=>PhysicalBank.raw (f z)):=root.second.second
  have at_:Numbers.N s (fun z=>(owner z.1 z.2).val):=PhysicalBank.read f bank n Sigma.snd row
  have second:=plus n row
  apply ((at_.both second).both (constant s []).computes).congr
  intro z
  let q:=finProdFinEquiv.symm z.2
  change pair (pair (tally (owner z.1 z.2).val) (tally (z.1.n+z.2.val))) []=
    pair (pair (tally (Initial.labelIds z.1.n z.1.m (.inl (z.1.T.owner q.1 q.2))).val)
      (tally (Initial.labelIds z.1.n z.1.m (.inr q)).val)) []
  rw [Initial.variable_label,Initial.clause_label]
  have eq:q.2.val+3*q.1.val=z.2.val:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply z.2)
  rw [eq]
  rfl

theorem requests_file:Computes raw (fun p=>Sequence.requests (List.ofFn (request p))):=by
  apply (FiniteBatch.original (fun p i=>chunk (request p i)) count_file request_file).congr
  intro p
  rw [requests_flat,List.map_ofFn]
  rfl

theorem initial_file:Computes raw (Sequence.State.raw∘initial):=by
  have root:Computes raw raw:=(copy raw).computes
  have dims:Computes raw (Initial.header∘(fun p:Input=>(p.n,p.m))):=root.first.both root.second.first
  have g:=dims.then_ (Initial.original.reindex (fun p:Input=>(p.n,p.m)))
  exact g.both requests_file

def target (p:Input):PhysicalGraph:=(initial p).result
theorem original:Computes raw (PhysicalGraph.raw∘target):=
  initial_file.then_ (Sequence.State.original.reindex initial)
theorem graph_file:Computes raw (fun p=>(target p).allowed.raw):=
  original.then_ (PhysicalGraph.allowed_file.reindex target)

end Paper7.DegreeThreeHamiltonian.Compiler
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.initial_file
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.original
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.graph_file
