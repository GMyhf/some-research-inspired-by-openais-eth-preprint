import Paper7.NormalBarrierBinaryPathFanout
import Paper7.NormalBarrierBinaryPathOldPorts
import Paper7.NormalBarrierBinaryPathEntry

/-! Compile the supplemental equality fanout for repeated tap names.
Each original wire has one ordered file of vertices along its replacement
chain. The joint carrying witness name i has the segment immediately before
it as that witness's distinct physical outlet. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Shared
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle
open Fingerprint WordClass.Physical NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
variable {E S:Type} {w:ℕ} (H:Host E S w)
theorem visit_order [DecidableEq E] (e:E):
    List.ofFn (fun k:Fin (count H e)=>((order H e) k).val)=(List.finRange w).filter (fun i=>decide (H.wire i=e)):=by
  classical
  let f:=fun k:Fin (count H e)=>((order H e) k).val
  have sorted:List.Sorted (·<·) (List.ofFn f):=List.pairwise_ofFn.mpr (fun i j h=>
    ((family H e).orderIsoOfFin rfl).strictMono h)
  apply List.Sorted.eq_of_mem_iff sorted ((List.pairwise_lt_finRange w).filter _)
  intro i;rw [List.mem_ofFn,List.mem_filter]
  constructor
  · rintro ⟨j,rfl⟩;exact ⟨List.mem_finRange _,decide_eq_true ((order H e) j).property⟩
  · rintro ⟨_,h⟩;let x:{i//H.wire i=e}:=⟨i,of_decide_eq_true h⟩
    exact ⟨(order H e).symm x,congrArg Subtype.val ((order H e).apply_symm_apply x)⟩
structure Given where
  a:ExtensionNetwork.Source
  q:OriginalOutlets a
def Given.src (v:Given):=pair v.a.raw (OwnedTemplateFiles.table (fun i=>tally (v.q.wire i).val))
def Given.middle (v:Given) (e:Fin v.a.graph.E):=List.ofFn (fun k:Fin (count v.q.host e)=>
  v.a.graph.V+v.a.graph.H+((order v.q.host e) k).val)
def Given.points (v:Given) (e:Fin v.a.graph.E):=
  (v.a.graph.x e).val::(v.middle e++[v.a.graph.V+(v.a.graph.y e).val])
def spell (n:ℕ):Word:=Files.pair (tally n) []
theorem selected_words {A:Type} (p:A→Prop) [DecidablePred p] (g:A→ℕ) (xs:List A):
    xs.flatMap (fun i=>if p i then spell (g i) else [])=(xs.filter (fun i=>decide (p i))).flatMap (spell∘g):=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>by_cases h:p i <;>simp [h,ih]
def Given.output (v:Given):=OwnedTemplateFiles.table (fun e=>(v.points e).flatMap spell)
abbrev EdgeAt:=At (fun v:Given=>v.a.graph.E)
def edgeSrc:=indexed Given.src (fun v=>v.a.graph.E)
abbrev PairAt:=At (fun q:EdgeAt=>q.1.a.width)
def at_:=indexed edgeSrc (fun q=>q.1.a.width)
theorem name_ (side:Bool):Num edgeSrc (fun e=>OldPorts.name side ⟨e.1.a.base,e.2⟩):=
  ((copy edgeSrc).first.first.first.both (copy edgeSrc).second).then_
    ((OldPorts.number side).reindex (fun e:EdgeAt=>(⟨e.1.a.base,e.2⟩:OldPorts.Request)))
theorem oldV:Num edgeSrc (fun e=>e.1.a.graph.V):=(copy edgeSrc).first.first.first.then_ ((OriginalGraph.field 1).reindex (fun e:EdgeAt=>e.1.a.base))
theorem oldH:Num edgeSrc (fun e=>e.1.a.graph.H):=(copy edgeSrc).first.first.first.then_ ((OriginalGraph.field 2).reindex (fun e:EdgeAt=>e.1.a.base))
theorem hit_:Flag at_ (fun e=>decide (e.1.1.q.wire e.2=e.1.2)):=by
  have wire:Num at_ (fun e=>(e.1.1.q.wire e.2).val):=
    OwnedTemplateFiles.select (fun e:PairAt=>fun i=>tally (e.1.1.q.wire i).val) (copy at_).first.first.second Sigma.snd (copy at_).second
  apply (Rows.present wire (copy at_).first.second).congr;intro e;simp [Rows.tallyEq,Fin.ext_iff]
theorem joints_:Prints edgeSrc (fun e=>(e.1.middle e.2).flatMap spell):=by
  let src:=at_
  have x:Num at_ (fun e=>e.1.1.a.graph.V+e.1.1.a.graph.H+e.2.val):=
    ((copy at_).first.then_ ((oldV.tallyAdd oldH).reindex Sigma.fst)).tallyAdd (copy at_).second
  have one:=MaskFile.choose hit_ (x.both (Files.constant src [])) (Files.constant src [])
  have n:=OwnedTemplateFiles.count (fun e:EdgeAt=>fun i=>tally (e.1.q.wire i).val) (copy edgeSrc).first.second
  let term:=fun (a:EdgeAt) (i:Fin a.1.a.width)=>if a.1.q.wire i=a.2 then spell (a.1.a.graph.V+a.1.a.graph.H+i.val) else []
  have each:Prints at_ (fun q=>term q.1 q.2):=one.congr (by intro q;simp [term,spell])
  apply (ChoiceGrid.collect edgeSrc _ term n each).congr;intro e
  have ids:=visit_order e.1.q.host e.2
  change _=(List.ofFn (fun k:Fin (count e.1.q.host e.2)=>e.1.a.graph.V+e.1.a.graph.H+((order e.1.q.host e.2) k).val)).flatMap spell
  let f:=fun k:Fin (count e.1.q.host e.2)=>((order e.1.q.host e.2) k).val
  let g:=fun i:Fin e.1.a.width=>e.1.a.graph.V+e.1.a.graph.H+i.val
  have seq:List.ofFn (fun k=>g (f k))=(List.ofFn f).map g:=(List.map_ofFn (f:=f) (g:=g)).symm
  change _=(List.ofFn (fun k=>g (f k))).flatMap spell
  rw [seq,show List.ofFn f=_ from ids,List.flatMap_map]
  exact selected_words (fun i=>e.1.q.wire i=e.2) g _
theorem ordinary:Prints Given.src Given.output:=by
  have E:Num Given.src (fun v=>v.a.graph.E):=(copy Given.src).first.first.then_ ((OriginalGraph.field 0).reindex (fun v:Given=>v.a.base))
  have l:=(name_ false).both (Files.constant edgeSrc [])
  have r:=(oldV.tallyAdd (name_ true)).both (Files.constant edgeSrc [])
  apply OwnedTemplateFiles.collect Given.src _ _ E
  apply (l.append (joints_.append r)).congr;intro e
  simp [Given.points,spell,OldPorts.name,ExtensionNetwork.Source.base]

def siteId (v:Given):Sites v.q.host→ℕ
  | .inl s=>s.val
  | .inr j=>v.a.graph.V+v.a.graph.H+(joints v.q.host j).val
theorem middle_joint (v:Given) (e:Fin v.a.graph.E) (j:Fin (count v.q.host e)):
    (v.middle e)[j.val]?=some (siteId v (.inr ⟨e,j⟩)):=by
  change (List.ofFn _)[j.val]?=_
  rw [List.getElem?_ofFn,dif_pos j.isLt];rfl
theorem ends_in_file (v:Given) (e:Fin v.a.graph.E) (j:Fin (count v.q.host e+1)):
    (v.points e)[j.val]?=some (siteId v (ends v.q.host ⟨e,j⟩ false)) ∧
    (v.points e)[j.val+1]?=some (siteId v (ends v.q.host ⟨e,j⟩ true)):=by
  have m:(v.middle e).length=count v.q.host e:=List.length_ofFn
  constructor
  · by_cases h:0<j.val
    · let k:Fin (count v.q.host e):=⟨j.val-1,by have:=j.isLt;omega⟩
      have i:j.val=k.val+1:=by dsimp [k];omega
      have inside:k.val<(v.middle e).length:=by rw [m];exact k.isLt
      have atJoint:ends v.q.host ⟨e,j⟩ false=.inr ⟨e,k⟩:=by simp only [ends,dif_pos h];rfl
      rw [Given.points,i,List.getElem?_cons_succ,List.getElem?_append_left inside,atJoint]
      exact middle_joint v e k
    · have z:j=0:=Fin.ext (by change j.val=0;omega)
      subst j;rw [show ends v.q.host ⟨e,0⟩ false=.inl (v.q.host.endpt e false) from ends_first ..];rfl
  · rw [Given.points,List.getElem?_cons_succ]
    by_cases h:j.val<count v.q.host e
    · have atJoint:ends v.q.host ⟨e,j⟩ true=.inr ⟨e,⟨j.val,h⟩⟩:=by simp only [ends,dif_pos h]
      rw [List.getElem?_append_left (by omega),atJoint]
      exact middle_joint v e ⟨j.val,h⟩
    · have z:j=Fin.last _:=Fin.ext (by change j.val=count v.q.host e;have:=j.isLt;omega)
      subst j;rw [show ends v.q.host ⟨e,Fin.last _⟩ true=.inl (v.q.host.endpt e true) from ends_last ..]
      rw [List.getElem?_append_right (by simp [m])];simp [m,siteId];rfl
theorem named_outlet (v:Given) (i:Fin v.a.width):
    (v.points (v.q.wire i))[(index v.q.host i).val+1]?=some (v.a.graph.V+v.a.graph.H+i.val):=by
  let j:Joint v.q.host:=⟨v.q.wire i,index v.q.host i⟩
  have name:joints v.q.host j=i:=by
    change ((order v.q.host _) ((order v.q.host _).symm ⟨i,rfl⟩)).val=i
    rw [Equiv.apply_symm_apply]
  have at_:=(ends_in_file v j.1 j.2.castSucc).2
  change (v.points j.1)[j.2.val+1]?=some (siteId v (ends v.q.host (before v.q.host j) true)) at at_
  rw [before_right] at at_
  simpa only [siteId,name] using at_
end Paper7.NormalBarrier.BinaryPath.Shared
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.ordinary
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.ends_in_file
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.named_outlet
