import Paper7.WordClassMutableBits

noncomputable section
namespace Paper7.WordClass.Physical.Mutable
open NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation
open WordSimulation WordSimulation.MultiTape Interpreter Flat
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem input_bit (x:Fin n→Bool) (j:ℕ):(List.ofFn x)[j]?.getD false=external x j := by
  by_cases h:j<n <;> simp [external,h]

namespace Job

theorem raw : Prints start (fun z=>return_ z.a z.x) := by
  let data:=copy start
  let sz:=fun z:Job=>z.a.arena
  let source:=indexed start sz
  have x_:Prints source (fun p=>List.ofFn p.1.x):=(copy source).first.then_ (data.second.reindex Sigma.fst)
  have one:=at_bit x_ (copy source).second
  have initial_:Prints start (fun z=>state z 0):=by
    apply (vector start sz (fun z i=>(List.ofFn z.x)[i.val]?.getD false) data.first.first one).congr
    intro z
    unfold state
    apply congrArg List.ofFn
    funext j
    exact input_bit z.x j.val
  have bank:= (data.first.second.first.both initial_).then_ execute
  apply (gather data.first.second.second bank).congr
  intro z
  apply List.map_congr_left
  intro idx mem_
  have fit:idx<z.a.arena:=z.a.named idx mem_
  have room:idx<(state z z.a.body.length).length:=by simpa only [state,List.length_ofFn] using fit
  rw [List.getElem?_eq_getElem room,Option.getD_some]
  simp [state,mem]

theorem realized : Prints start (fun z=>List.ofFn (result (program z.a) z.x 1)) :=
  raw.congr (fun z=>(native z.a z.x).symm)

end Job
end Paper7.WordClass.Physical.Mutable
#print axioms Paper7.WordClass.Physical.Mutable.Job.realized
