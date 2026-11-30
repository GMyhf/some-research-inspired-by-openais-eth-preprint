import Paper7.QuantumLocalSpinMask

/-! Recover a full representative spin assignment from the actual D1
ordered port request. Each edge outside the requested incidence fibre
receives zero, and each edge in it receives precisely its original bit. -/
noncomputable section
namespace Paper7.QuantumLocalSpins
open NativePhysicalSlots NativeDfsNetwork.PortWords NativeGraphTrial NativeDfsLeaf NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter
structure Query (s:Bool) where
  E:ℕ
  V:ℕ
  B:ℕ
  q:Fin (if s then B else V)
  x:Fin E→Fin V
  y:Fin E→Fin B
  Y:Fin E→Bool
  X:Fin E→Bool
  σ:Fin E→Bool
def Query.flags_ (a:Query s):=filter_ s a.x a.y a.q.val
def Query.frame_ (a:Query s):=RawFamily.binarySource (by decide:4≤252) (NativeDfsLeaf.values a.E a.V a.B a.q.val) (rawEdges a.x a.y a.Y a.X)
def Query.word_ (a:Query s):=selected s a.x a.y a.q.val a.σ
def Query.source (a:Query s):=pair (Fields.bits a.frame_) a.word_
def Query.scatter (a:Query s):NativeDfsNetwork.Scatter.Input where
  n:=a.E
  flags:=a.flags_
  bits:=fun j=>a.σ (physical a.flags_ j)
def Query.full (a:Query s) (e:Fin a.E):Bool:=if a.flags_ e then a.σ e else false
theorem ordered (a:Query s):List.ofFn a.scatter.bits=a.word_:=by
  change List.ofFn (a.σ∘(slots a.flags_).get)=(slots a.flags_).map a.σ
  rw [Function.comp_def,List.ofFn_comp' (slots a.flags_).get a.σ,List.ofFn_get]
theorem same (a:Query s) (e:Fin a.E):a.scatter.positions e=a.full e:=by
  classical
  change (if h:a.flags_ e=true then a.σ (physical a.flags_ (ordinal a.flags_ e h)) else false)=_
  by_cases on_:a.flags_ e=true
  · rw [dif_pos on_,occupied_ordinal,Query.full,if_pos on_]
  · rw [dif_neg on_,Query.full,if_neg on_]
theorem expanded (s:Bool):Prints (Query.source (s:=s)) (fun a=>List.ofFn a.full):=by
  let src:=Query.source (s:=s)
  let one:=copy src
  have first_:Prints src (fun a=>Fields.bits a.frame_):=one.first
  obtain ⟨D,o,F,A,e,runs,flags_⟩:=ordinary s
  have real:Prints src (fun a=>List.ofFn a.flags_):=first_.raw runs (fun a=>flags_ _ _ _ _ a.x a.y a.Y a.X a.q.isLt)
  have req:Prints src (fun a=>a.scatter.source):=(real.both one.second).congr (fun a=>by rw [NativeDfsNetwork.Scatter.Input.source,ordered];rfl)
  have reached:=req.then_ (NativeDfsNetwork.Scatter.ordinary.reindex (Query.scatter (s:=s)))
  exact reached.congr (fun a=>congrArg List.ofFn (funext (same a)))
#print axioms expanded
end Paper7.QuantumLocalSpins
end
