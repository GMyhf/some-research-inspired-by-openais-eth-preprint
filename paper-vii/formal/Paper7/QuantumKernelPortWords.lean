import Paper7.QuantumKernelRequest
import Paper7.QuantumLocalEntries

/-! Expand the ordered D1 port input on the actual original graph.
A single returned word uses the very same global edge identifiers as
the stored local matrix and gate expressions. -/
noncomputable section
namespace Paper7.QuantumKernelRequest
open NativeDfsControl.Files NativeDfsLeaf NativePhysicalSlots NativeGraphTrial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter
def Query.full (q:Query s) (side:Bool) (e:Fin (edges s q.i)):Bool:=
  QuantumLocalEntries.restore (filter_ side (le s q.i) (re s q.i) (q.localID side)) q.σ e
def Query.onSide (q:Query s) (side:Bool) (valid:(!q.isLeft)=side):QuantumLocalSpins.Query side where
  E:=edges s q.i
  V:=lefts s q.i
  B:=rights s q.i
  q:=⟨q.localID side,by
    have room:=q.address.isLt
    change Bool.not (decide (q.address.val<lefts s q.i))=side at valid
    cases side with
    | false=>simpa only [Query.localID,Bool.false_eq_true,↓reduceIte,Bool.not_eq_false',decide_eq_true_eq] using valid
    | true=>change q.address.val-lefts s q.i<rights s q.i;by_cases h:q.address.val<lefts s q.i
            · simp [h] at valid
            · omega⟩
  x:=le s q.i
  y:=re s q.i
  Y:=fun _=>false
  X:=fun _=>false
  σ:=q.σ
theorem one {α:Type u} (fetch:α→Query s) (side:Bool) (valid:∀j,(!(fetch j).isLeft)=side):
    Prints (Query.source∘fetch) (fun j=>List.ofFn ((fetch j).full side)):=by
  let src:=Query.source∘fetch;let get:=fun j=>(fetch j).onSide side (valid j)
  let R:=(root s).reindex fetch;let id_:=(ordinal s).reindex fetch;let q:=copy src
  have local_:Prints src (fun j=>tally ((fetch j).localID side)):=by
    cases side with
    | false=>exact id_
    | true=>apply ((id_.both R.second.first).then_ (difference _ _)).congr
            intro j;simp only [Function.comp_apply,Query.localID,↓reduceIte,tally,List.length_replicate]
  let env:=fun j=>values (get j).E (get j).V (get j).B (get j).q.val
  have dims (u:Fin 4):Prints src (fun j=>tally (env j u)):=by
    fin_cases u
    · exact R.first
    · exact R.second.first
    · exact R.second.second.first
    · exact local_
  have geom:=R.second.second.second
  have hdr:=frame src (by decide:4≤252) env (fun j=>geo s (fetch j).i) dims geom
  have word:Prints src (fun j=>(get j).word_):=q.second.second.congr (fun j=>by change (fetch j).spins (!(fetch j).isLeft)=(fetch j).spins side;rw [valid j])
  exact (hdr.both word).then_ (QuantumLocalSpins.expanded side |>.reindex get)
theorem original (s:Bool):Prints (Query.source (s:=s)) (fun q=>List.ofFn (q.full (!q.isLeft))):=by
  apply chooseOn (Query.source (s:=s)) _ Query.isLeft (direction s)
  · let m:=fun q:{q:Query s//q.isLeft=true}=>q.val
    have yes (q:{q:Query s//q.isLeft=true}):(!(m q).isLeft)=false:=by simp [m,q.property]
    exact (one m false yes).congr (fun q=>by change List.ofFn ((m q).full false)=List.ofFn ((m q).full (!(m q).isLeft));rw [yes q])
  · let m:=fun q:{q:Query s//q.isLeft=false}=>q.val
    have no (q:{q:Query s//q.isLeft=false}):(!(m q).isLeft)=true:=by simp [m,q.property]
    exact (one m true no).congr (fun q=>by change List.ofFn ((m q).full true)=List.ofFn ((m q).full (!(m q).isLeft));rw [no q])
#print axioms original
end Paper7.QuantumKernelRequest
end
