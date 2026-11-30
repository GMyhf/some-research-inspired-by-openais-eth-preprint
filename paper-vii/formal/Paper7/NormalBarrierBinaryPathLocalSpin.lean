import Paper7.NormalBarrierBinaryPathOldPorts
import Paper7.NativeDfsScatteredFile
import Paper7.WordClassPhysicalLists
/-! A root local query provides one compact incident word. Read the
real physical geometry and expand that word to its occupied edge
positions before asking for individual gate, copy or state bits. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.LocalSpin
open NativeDfsActive NativeDfsNetwork NativeDfsLeaf NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NativePhysicalSlots WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
structure Query where
  g:OriginalGraph
  v:ℕ
  σ:Fin g.E→Bool
def Query.keep (t:Bool) (q:Query):Fin q.g.E→Bool:=filter_ t q.g.x q.g.y q.v
def Query.word (t:Bool) (q:Query):=selected t q.g.x q.g.y q.v q.σ
def Query.key (t:Bool) (q:Query):=pair q.g.source (pair (tally q.v) (q.word t))
def Query.data_ (t:Bool) (q:Query):Scatter.Input:=
  ⟨q.g.E,q.keep t,fun j=>q.σ (physical (q.keep t) j)⟩
theorem local_order (t:Bool) (q:Query):q.word t=List.ofFn (q.data_ t).bits:=by
  change (slots (q.keep t)).map q.σ=List.ofFn (fun j=>q.σ ((slots (q.keep t)).get j))
  apply List.ext_getElem <;>simp
theorem flags (t:Bool):Prints (Query.key t) (fun q=>List.ofFn (q.keep t)):=by
  let src:=Query.key t
  let n:=fun q:Query=>q.g.E
  let terms:=indexed src n
  have size:Num src n:=(copy src).first.then_ ((OriginalGraph.field 0).reindex Query.g)
  have nm:Num terms (fun k=>OldPorts.name t ⟨k.1.g,k.2⟩):=
    ((copy terms).first.first.both (copy terms).second).then_ ((OldPorts.number t).reindex
      (fun k:At n=>(⟨k.1.g,k.2⟩:OldPorts.Request)))
  have v:Num terms (fun k=>k.1.v):=(copy terms).first.second.first
  apply vector src n (Query.keep t) size
  apply (Rows.present v nm).congr;intro k
  simp only [Rows.tallyEq,Query.keep,filter_,OldPorts.name]
theorem expanded (t:Bool):Prints (Query.key t) (fun q=>(q.data_ t).out):=by
  have bits:Prints (Query.key t) (fun q=>List.ofFn (q.data_ t).bits):=
    (copy (Query.key t)).second.second.congr (local_order t)
  exact ((flags t).both bits).then_ (Scatter.ordinary.reindex (Query.data_ t))
theorem incident (t:Bool) (q:Query) (j:Fin q.g.E) (h:q.keep t j=true):(q.data_ t).positions j=q.σ j:=by
  change (if h':q.keep t j=true then q.σ (physical _ (ordinal _ j h')) else false)=_
  rw [dif_pos h,occupied_ordinal]
theorem port {α:Type} {src:α→Word} (t:Bool) (q:α→Query) (j:(a:α)→Fin (q a).g.E)
    (real:Prints src (Query.key t ∘q)) (num:Num src (fun x=>(j x).val))
    (at_:∀a,(q a).keep t (j a)=true):Flag src (fun a=>(q a).σ (j a)):=by
  have full:=real.then_ ((expanded t).reindex q)
  apply (Rows.readDefault full num).congr;intro a
  change [(List.ofFn ((q a).data_ t).positions)[(j a).val]?.getD false]=_
  have valid:(j a).val<((q a).data_ t).n:=(j a).isLt
  rw [List.getElem?_ofFn,dif_pos valid]
  exact congrArg List.singleton (incident t (q a) (j a) (at_ a))
end Paper7.NormalBarrier.BinaryPath.LocalSpin
#print axioms Paper7.NormalBarrier.BinaryPath.LocalSpin.port
