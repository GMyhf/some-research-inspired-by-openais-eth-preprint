import Paper7.DNNFOriginalPublicRecordMemory
import Paper7.DNNFOriginalPublicRecordReference

/-! The terminal tape of one fixed ordinary machine contains every
typed pin at every real index of the existing original normalized plan.
The original bag names, local clause values and all partial bridge
coordinates are reconstructed from the measured raw source bytes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagScan Origins OrdinaryFile.Writer

def pinPlane : RecordPin a w→Plane | .coordinate _=>.coordinates | .kind _=>.kinds | .label _=>.labels | .allowed _=>.allowed
def pinLevel : RecordPin a w→ℕ | .coordinate q=>q.1.val | _=>0
def pinColumn : RecordPin a w→ℕ | .coordinate q=>offset q.2 | .kind k=>(kindIndex k).val | .label j=>j.val | .allowed r=>r.val
def recordAddress (g : Geometry d) (v : Fin d→ℕ) (w a i : ℕ) (p : RecordPin a w):=
  let f:=pinPlane p
  Cuboid.index ((g.recordStart f).eval v) (height w f) (widthOf a (2^w) f) i (pinLevel p) (pinColumn p)
def plan (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=originalPlan s (fun j=>reference s F w (ordinal s 0 j))

theorem pin_data {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w)
    (mem : ℤ→Bool) (planes : ∀p : Plane,p.At g v s F w ((g.recordStart p).eval v) mem) (i : ℕ)
    (hi:i<Operand.rowCount (postorder s).length w) (p : RecordPin (addressWidth m) w):
    mem (recordAddress g v w (addressWidth m) i p)=actualPin s F w i p:=by
  have count_:g.rowTotal.eval v=Operand.rowCount (postorder s).length w:=by
    simp only [Geometry.rowTotal,Term.times_value,Term.plus,Term.eval,Bin.eval,geo.events,geo.width,Operand.rowCount]
  have bound:=hi.trans_eq count_.symm
  cases p with
  | coordinate q=>exact planes .coordinates i bound q.1.val q.1.isLt (offset q.2) (BagScan.fit q.2)
  | kind k=>simpa only [recordAddress,pinPlane,pinLevel,pinColumn,Plane.data,actualPin,indexed_kind] using
      (planes .kinds i bound 0 (by change 0<1;decide) _ (kindIndex k).isLt)
  | label j=>exact planes .labels i bound 0 (by change 0<1;decide) j.val j.isLt
  | allowed r=>exact planes .allowed i bound 0 (by change 0<1;decide) r.val r.isLt

theorem source_row (s : Shape (Fin m)) (F : CNF (Fin m)) (w i : ℕ) (good : Proper s F w)
    (hi:i<(plan s F w).layout.count):
    i<Operand.rowCount (postorder s).length w ∧ actualPin s F w i=((plan s F w).atIndex i).run id:=by
  let ls:=generate w (postorder s)
  let data:=reference s F w
  let P:=plan s F w
  have equal:(ls.map (Origins.fields data))=flatRows P:=recorded data s
  have length_:ls.length=P.layout.count:=(List.length_map (f:=Origins.fields data)).symm.trans ((congrArg List.length equal).trans (flat_length P))
  have ix:i<ls.length:=hi.trans_eq length_.symm
  let r:=ls[i]
  have hit:(generate w (postorder s))[i]?=some r:=List.getElem?_eq_getElem ix
  have field:Origins.fields data r=P.atIndex i:=by
    have at_:=congrArg (fun l : List (Block Bool (RecordPin (addressWidth m) w))=>l[i]?) equal
    change (ls.map (Origins.fields data))[i]?=(flatRows P)[i]? at at_
    rw [List.getElem?_map,show ls[i]?=some r from hit,Option.map_some,List.getElem?_eq_getElem (hi.trans_eq (flat_length P).symm),flat_index P i hi] at at_
    exact Option.some.inj at_
  exact ⟨ix.trans_le (Operand.row_bound s w),(row_meaning s F w i r hit).trans ((reference_fields s F w good r).symm.trans (congrArg (fun b=>Block.run b id) field))⟩

theorem normalized_file : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let v:=measures s F w
    let src:=NativeBinary.memory (bytes (PrefixFile.envelope s F w))
    let A:=fixedGeometry.records
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ stopped A v src t ∧
      ∀i<(plan s F w).layout.count,∀p : RecordPin (addressWidth m) w,
        outputTape A v src t (recordAddress fixedGeometry v w (addressWidth m) i p)=((plan s F w).atIndex i).run id p:=by
  obtain ⟨C,e,hardware⟩:=execute fixedGeometry.records
  refine ⟨C,e,?_⟩;intro m s F w good
  let src:=NativeBinary.memory (bytes (PrefixFile.envelope s F w))
  let v:=measures s F w
  have geo:=exact_source s F w
  obtain ⟨t,ht,data,stop⟩:=hardware v _ (measures_bound s F w) src
  refine ⟨t,ht,stop,?_⟩;intro i hi p
  have planes:=all_planes fixedGeometry v w geo good src (fun _ _=>rfl)
  have actual:=source_row s F w i good hi
  rw [data]
  exact (pin_data fixedGeometry geo _ planes i actual.1 p).trans (congrFun actual.2 p)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.normalized_file
