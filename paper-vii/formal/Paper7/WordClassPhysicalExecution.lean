import Paper7.WordClassPhysicalTrace

/-! The executable record contains the original native opcode bodies, their
finite port references, the allotted step count, initialized constant/input
origins, and named output registers. All index arrays in this unpacked
public encoding are paid on the physical input tape. -/
noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def returnPorts (d:ProgramFile):=List.ofFn (fun j:Fin d.outputs.length=>(ref (registers d) d.outputs[j] (Nat.succ_pos _)).val)
def executable (d:ProgramFile) (n T:ℕ):W:=pair (stepRecord d) (pair (tally T)
  (pair (names (originTemplate d n)) (names (returnPorts d))))

namespace Trace
def source (z:Trace):=pair (executable z.d z.n z.T) (List.ofFn z.x)
def answer (z:Trace):=List.ofFn (result z.d z.x z.T)

theorem execute : Prints source answer := by
  let src:=copy source
  have template:=src.first.second.second.first
  have initial_:=initial_file d n x template src.second
  have iterations:=repeat_file src.first.first src.first.second.first
  have running:= (iterations.both initial_).then_ run
  have out:=gather src.first.second.second.second running.first
  apply out.congr
  intro z
  let bank:=fun j:Fin (registers z.d)=>executeTrace z.d (start z.d z.x) z.T (.reg j)
  change (returnPorts z.d).map (fun i=>(List.ofFn bank)[i]?.getD false)=List.ofFn _
  apply List.ext_getElem
  · simp [returnPorts]
  · intro j h h'
    have jj : j<z.d.outputs.length:=by simpa only [List.length_ofFn] using h'
    let r:=ref (registers z.d) z.d.outputs[j] (Nat.succ_pos _)
    change ((returnPorts z.d).map (fun i=>(List.ofFn bank)[i]?.getD false))[j]=_
    simp only [returnPorts,List.getElem_map,List.getElem_ofFn,Fin.getElem_fin]
    change (List.ofFn bank)[r.val]?.getD false=bank r
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using r.isLt),Option.getD_some,List.getElem_ofFn]

end Trace

theorem family_execution {α:Type} {src:α→W} (d:α→ProgramFile) (n T:α→ℕ) (x:(a:α)→Fin (n a)→Bool)
    (original:Prints src (fun a=>executable (d a) (n a) (T a))) (inputs:Prints src (fun a=>List.ofFn (x a))) :
    Prints src (fun a=>List.ofFn (result (d a) (x a) (T a))) :=
  (original.both inputs).then_ (Trace.execute.reindex (fun a=>⟨n a,d a,T a,x a⟩))

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.family_execution
