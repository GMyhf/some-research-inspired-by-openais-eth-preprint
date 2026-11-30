import Paper7.NativeValueMenuCodec
import Paper7.NativePublicBinaryFiles
import Paper7.GlobalParityPinOrderFile
import Paper7.QuantumBareParameters

/-! Translate a counted tuple guess to the exact compact ticket address
used by the original packet-entry machine, in packet/tile/mode order. -/
noncomputable section
namespace Paper7.NativeValueOracle.MenuCodec
open NativeDfsControl NativeDfsControl.Files NativeDfsBudget NativeDfsBudget.Masked NativeDfsBudget.Masked.Runtime
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeMoment NativeSourceProduct
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeBinary
open scoped BigOperators
attribute [local irreducible] Prints Computes

abbrev V:=ChoiceGrid.Guess grid
abbrev H (f:Frame_):ℕ:=(f.n+1).size
def entry (u:ChoiceGrid.At grid):Files.Word:=(BitStream.low (H u.1.1) (ChoiceGrid.value grid u) []).reverse
def rawAddress (v:V):Files.Word:=(List.finRange v.1.weights.length).flatMap (fun i=>entry ⟨v,i⟩)

theorem width:Prints MenuWeights.src (fun f=>tally (H f)):=by
  have field:Prints MenuWeights.src (fun f=>tally (f.n+1+1)):=(MenuWeights.field 3).successor.successor
  apply (NativePublicNumbers.logarithm_from _ (fun f:Frame_=>f.n+1+1) (fun _=>Nat.succ_pos _) field).congr
  intro f;exact congrArg tally (QuantumBare.bitwidth (f.n+1))

theorem entry_file:Prints (ChoiceGrid.At.file grid) entry:=by
  let src:=ChoiceGrid.At.file grid;let a:=fun u:ChoiceGrid.At grid=>u.1.1
  have bound (u:ChoiceGrid.At grid):ChoiceGrid.value grid u<2^(H u.1.1):=
    ((ChoiceGrid.value_le grid u).trans_lt (Nat.lt_succ_self _)).trans (Nat.size_le.mp le_rfl)
  have written:=NativePublicNumbers.binary_from src (fun u=>H (a u)) (ChoiceGrid.value grid) bound
    ((copy src).first.first.then_ (width.reindex a)) (ChoiceGrid.number grid limits.cols)
  exact written.congr (fun u=>PermissionExposedParameterField.field_reverse _ _ (bound u))

theorem bytes:Prints (ChoiceGrid.source grid) rawAddress:=ChoiceGrid.collect (ChoiceGrid.source grid)
  (fun v=>v.1.weights.length) (fun v i=>entry ⟨v,i⟩) ((copy (ChoiceGrid.source grid)).first.then_ (MenuWeights.count_.reindex Sigma.fst)) entry_file

theorem ordered {B R K:ℕ} (f:Fin ((B*R)*K)→List X) (ex:ℕ→ℕ→ℕ→List X)
    (agree:∀(p:Fin B) (r:Fin R) (k:Fin K),f (finProdFinEquiv (finProdFinEquiv (p,r),k))=ex p.val r.val k.val):
    (List.ofFn f).flatten=(List.range B).flatMap (fun p=>(List.range R).flatMap (fun r=>(List.range K).flatMap (ex p r))):=by
  rw [GlobalParityPinOrderFile.splitGroups f,GlobalParityPinOrderFile.splitGroups]
  apply GlobalParityPinOrderFile.columns;intro p;apply GlobalParityPinOrderFile.columns;intro r
  apply GlobalParityPinOrderFile.columns;intro k
  convert agree p r k using 2
  apply Fin.ext;simp [GlobalParityPinOrderFile.linear,finProdFinEquiv];ring

theorem original (f:Frame_) (x:{x:Guess f//yes f x=true}):rawAddress ⟨f,x.val⟩=
    addressFile (labels f.tag) f.d (Original.address (symbols (labels f.tag) f.d) (decoded f x).val) (H f):=by
  let p:=decoded f x;let z:=labels f.tag;let s:=symbols z f.d;let A:=Original.address s p.val
  let D:=((packets f.tag)*2^(f.d.val+1))*f.n
  have shape:f.weights.length=D:=List.length_ofFn
  let r:=fun i:Fin D=>entry ⟨⟨f,x.val⟩,i.cast shape.symm⟩
  have narrow (i:Fin D):ChoiceGrid.value grid ⟨⟨f,x.val⟩,i.cast shape.symm⟩=
      p.val.val.get (i.cast (shape.symm.trans (lengths f p).symm)):=by
    have eq:=read_nums f x
    have seen:=List.getElem_of_eq (show p.val.val=nums f x.val from eq) (i:=i.val) (i.cast (shape.symm.trans (lengths f p).symm)).isLt
    simp only [nums,ChoiceGrid.digits,List.getElem_ofFn] at seen;exact seen.symm
  have align:rawAddress ⟨f,x.val⟩=(List.ofFn r).flatten:=by
    unfold rawAddress;rw [List.flatMap_def];apply congrArg List.flatten
    apply List.ext_getElem
    · simp only [List.length_map,List.length_finRange,List.length_ofFn];exact shape
    · intro j hj hk;simp only [List.getElem_map,List.getElem_ofFn]
      apply congrArg (fun i:Fin f.weights.length=>entry ⟨⟨f,x.val⟩,i⟩);apply Fin.ext
      exact congrArg Fin.val (List.getElem_finRange _)
  rw [align];unfold addressFile exponentFile blocks indexFile
  apply ordered;intro p' rr k;let i:=Original.indexOf p' rr k
  change (BitStream.low (H f) (ChoiceGrid.value grid ⟨⟨f,x.val⟩,i.cast shape.symm⟩) []).reverse=_
  rw [narrow];have cell:=Original.number_in_source s p p' rr k
  have bound:i.val<p.val.val.length:=(i.cast (shape.symm.trans (lengths f p).symm)).isLt
  change (BitStream.low (H f) (p.val.val[i.val]'bound) []).reverse=(BitStream.low (H f) (addressValue z f.d A p'.val rr.val k.val) []).reverse
  rw [addressValue,dif_pos p'.isLt,dif_pos rr.isLt,dif_pos k.isLt,cell]

end Paper7.NativeValueOracle.MenuCodec
#print axioms Paper7.NativeValueOracle.MenuCodec.original
#print axioms Paper7.NativeValueOracle.MenuCodec.bytes
