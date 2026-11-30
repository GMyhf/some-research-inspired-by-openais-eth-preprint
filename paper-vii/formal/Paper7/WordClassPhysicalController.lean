import Paper7.WordClassPhysicalBankFold

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem input_values (a:Fin n→Bool):values (inputValues n a)=[false]++List.ofFn a := by
  simp only [values,inputValues,List.ofFn_add,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta]
  apply congrArg₂ List.append
  · rw [List.ofFn_succ];rfl
  · apply congrArg List.ofFn;funext j;exact @Fin.addCases_right 1 n (fun _=>Bool) (fun _=>false) a j

def controllerRecord (P n q:ℕ) (d:Controller) : W :=
  let h:0<1+n:=by omega
  let ls:=instructionList P (1+n) h d.body
  let ports:=normalized (extent P (1+n) d.body) (Nat.add_pos_left h _) d.outputs q
  pair (tally P) (pair (FoldFiles.frames ls) (names ports))

structure ControllerCall where
  P : ℕ
  n : ℕ
  q : ℕ
  data : Controller
  input : Fin n→Bool

namespace ControllerCall

def sweep (z:ControllerCall):Sweep:=⟨z.P,inputValues z.n z.input,z.data.body⟩
def source (z:ControllerCall):=pair (controllerRecord z.P z.n z.q z.data) (List.ofFn z.input)
def output (z:ControllerCall):=List.ofFn (fun j:Fin z.q=>(runController z.P z.n z.q z.data z.input)[j])

theorem run : Prints source output := by
  let raw:=copy source
  have args:Prints source (FoldFiles.base Sweep.instructions Sweep.state∘sweep):=
    (raw.first.second.first.both (raw.first.first.both ((constant source [false]).append raw.second))).congr (by
      intro z;change pair _ (pair _ ([false]++List.ofFn z.input))=pair _ (pair _ (values (inputValues z.n z.input)))
      rw [input_values];rfl)
  have cooked:=args.then_ (Sweep.run.reindex sweep)
  have select:=gather raw.first.second.second cooked
  apply select.congr
  intro z
  let bank:=evaluateRows z.P z.data.body (inputValues z.n z.input)
  have shape:bank.slots=extent z.P (1+z.n) z.data.body:=evaluated_slots ..
  change (normalized (extent z.P (1+z.n) z.data.body) _ z.data.outputs z.q).map
    (fun j=>(values bank)[j]?.getD false)= _
  have congruent (a b:ℕ) (p:0<a) (q:0<b) (same:a=b) :
      normalized a p z.data.outputs z.q=normalized b q z.data.outputs z.q := by subst b;rfl
  rw [←congruent bank.slots _ bank.nonempty _ shape,values,Call.normalized_reads]
  unfold output
  apply congrArg List.ofFn
  funext j
  simp [runController,bank,pin,wires]

end ControllerCall
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.ControllerCall.run
