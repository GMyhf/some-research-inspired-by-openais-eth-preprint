import Paper7.DegreeThreePhysicalFile

/-! Fixed-address rows for the fourteen new slots and measured access to
the two selected original edges. The offsets below are checked against the
actual universal XOR endpoint functions on every slot. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

def startIndex:Fin 14→Fin 8:=![0,6,0,1,0,1,2,2,3,4,5,5,6,7]
def endIndex:Fin 14→Fin 8:=![0,0,7,0,1,3,0,4,2,5,3,7,4,6]
theorem start_new (p:Job) (j:Fin 14):
    (finSumFinEquiv (p.srcSum (.inr j))).val=
      (if j=0 then (p.G.src p.a).val else if j=2 then (p.G.src p.b).val else p.G.N+(startIndex j).val):=by
  fin_cases j <;>rfl
theorem end_new (p:Job) (j:Fin 14):
    (finSumFinEquiv (p.dstSum (.inr j))).val=
      (if j=1 then (p.G.dst p.a).val else if j=3 then (p.G.dst p.b).val else p.G.N+(endIndex j).val):=by
  fin_cases j <;>rfl

variable {α:Type} {s:α→Word} {p:α→Job}
theorem host (f:Computes s (raw∘p)):Computes s (PhysicalGraph.raw∘Job.G∘p):=f.first
theorem edgeA (f:Computes s (raw∘p)):Numbers.N s (fun x=>(p x).a.val):=
  signal_index (host f) (fun x=>(p x).u) f.second.first
theorem edgeB (f:Computes s (raw∘p)):Numbers.N s (fun x=>(p x).b.val):=
  signal_index (host f) (fun x=>(p x).v) f.second.second

theorem fixed_address (f:Fin 14→Fin 8) (j:α→Fin 14) (ix:Numbers.N s (fun x=>(j x).val)):
    Numbers.N s (fun x=>(f (j x)).val):=
  PhysicalBank.read (fun _=>f) (constant s (PhysicalBank.raw f)).computes (const s 8) j ix

theorem start_file (f:Computes s (raw∘p)) (j:α→Fin 14) (ix:Numbers.N s (fun x=>(j x).val)):
    Numbers.N s (fun x=>(finSumFinEquiv ((p x).srcSum (.inr (j x)))).val):=by
  have g:=host f
  have a_:=source_index g (fun x=>(p x).a) (edgeA f)
  have b_:=source_index g (fun x=>(p x).b) (edgeB f)
  have k:=plus (sizeN g) (fixed_address startIndex j ix)
  apply (chooseN (equals ix (const s 0)) a_ (chooseN (equals ix (const s 2)) b_ k)).congr
  intro x;dsimp only [Function.comp_apply];rw [start_new]
  generalize j x=t;fin_cases t <;>rfl
theorem end_file (f:Computes s (raw∘p)) (j:α→Fin 14) (ix:Numbers.N s (fun x=>(j x).val)):
    Numbers.N s (fun x=>(finSumFinEquiv ((p x).dstSum (.inr (j x)))).val):=by
  have g:=host f
  have a_:=target_index g (fun x=>(p x).a) (edgeA f)
  have b_:=target_index g (fun x=>(p x).b) (edgeB f)
  have k:=plus (sizeN g) (fixed_address endIndex j ix)
  apply (chooseN (equals ix (const s 1)) a_ (chooseN (equals ix (const s 3)) b_ k)).congr
  intro x;dsimp only [Function.comp_apply];rw [end_new]
  generalize j x=t;fin_cases t <;>rfl
end Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.start_file
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.end_file
