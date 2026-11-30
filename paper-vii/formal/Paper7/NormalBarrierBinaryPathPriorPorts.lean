import Paper7.NormalBarrierBinaryPathHalfValues
import Paper7.NormalBarrierBinaryPathLayoutFile
import Paper7.NormalBarrierBinaryPathPriorFile

/-! Recover an old circuit's ordered incident word from a query in the
subdivided graph. A redirected old right endpoint reads its new stub.
Parallel old edges retain their original order. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.PriorPorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open NativeDfsNetwork.PortWords WordClass.Physical Geometry Fingerprint BitPath
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

structure Query where
  p:Geometry.Job
  cache:Word
  v:ExtensionNetwork.Site p.a.graph
  σ:Fin (Links p.a*2)→Bool
def Query.site (a:Query):Vertex a.p.a:=BitPath.prior a.v
def Query.spin (a:Query):LocalSpin.Query:=⟨a.p.original (pair a.p.input a.cache),(vertex a.p.a a.site).val,a.σ⟩
def Query.raw (a:Query):=a.spin.key false
def Query.y (a:Query):=reading a.p a.site a.σ
def Query.ps (a:Query):=BitPath.oldPorts a.p.q.host a.y a.v
def Query.used (a:Query) (side:Bool) (e:Fin a.p.a.graph.E):Wire a.p.a:=
  if side then (BitPath.wireAt a.p.q.host e).elim (BitPath.old e) BitPath.stub else BitPath.old e
theorem Query.endpoint (a:Query) (side:Bool) (e:Fin a.p.a.graph.E):
    BitPath.endpoint a.p.q.host (a.used side e) side=BitPath.prior (ExtensionNetwork.endpoint a.p.a.graph e side):=by
  cases side with
  | false=>rfl
  | true=>cases h:BitPath.wireAt a.p.q.host e with
    | none=>simp [Query.used,BitPath.endpoint,h];rfl
    | some i=>simp [Query.used,BitPath.endpoint,h,show a.p.q.host.wire i=e from BitPath.wireAt_sound a.p.q.host h];rfl
theorem Query.input_bit (a:Query) (side:Bool) (e:Fin a.p.a.graph.E):a.y (a.used side e)=BitPath.inputBit a.p.q.host a.y e side:=by
  cases side with
  | false=>rfl
  | true=>cases h:BitPath.wireAt a.p.q.host e <;>simp [Query.used,BitPath.inputBit,h]
def Query.keep (p:Query) (side:Bool) (e:Fin p.p.a.graph.E):=decide (ExtensionNetwork.endpoint p.p.a.graph e side=p.v)
def Query.word (p:Query) (side:Bool):=(List.finRange p.p.a.graph.E).flatMap
  (fun e=>if p.keep side e then [p.y (p.used side e)] else [])
abbrev Link:=At (fun p:Query=>p.p.a.graph.E)
def stream:=indexed Query.raw (fun p=>p.p.a.graph.E)
def fromLink (k:Link):Geometry.Old:=⟨k.1.p,k.2⟩
theorem root_:Prints Query.raw (Job.input∘Query.p):=(copy Query.raw).first.second.second.first
theorem link_:Prints stream (Geometry.oldInput∘fromLink):=(((copy stream).first.then_ (root_.reindex Sigma.fst)).both (copy stream).second)
theorem number (side:Bool):Num stream (fun k=>(wire k.1.p.a (k.1.used side k.2)).val):=by
  cases side with
  | false=>exact (copy stream).second
  | true=>
    have E:=link_.first.then_ (oldE.reindex (fun k:Link=>k.1.p))
    have hit_:=link_.then_ (hit_read.reindex fromLink)
    have old:Num stream (fun k=>k.2.val):=(copy stream).second
    apply (hit_.ifEmpty old (E.tallyAdd (subNum hit_ (constant stream (tally 1))))).congr
    intro k;change (if (tally (hit (fromLink k))).length=0 then _ else _)=_
    rw [hit_correct]
    cases h:BitPath.wireAt k.1.p.q.host k.2 with
    | none=>simp [fromLink,h,Query.used,tally,wire,sumIds]
    | some i=>simp [fromLink,h,Query.used,tally,wire,sumIds]
theorem old_name (side:Bool):Num stream (fun k=>(ExtensionNetwork.endpoint k.1.p.a.graph k.2 side).val):=by
  cases side
  · exact link_.then_ ((oldName false).reindex fromLink)
  · exact (link_.first.then_ (oldV.reindex (fun k:Link=>k.1.p))).tallyAdd (link_.then_ ((oldName true).reindex fromLink))
theorem check (side:Bool):Flag stream (fun k=>k.1.keep side k.2):=by
  have v:Num stream (fun k=>k.1.v.val):=(copy stream).first.second.first
  apply (Rows.present (old_name side) v).congr;intro x
  simp only [Rows.tallyEq,Query.keep,Fin.ext_iff]
theorem gather (side:Bool):Prints Query.raw (fun p=>p.word side):=by
  let keep:=fun k:Link=>k.1.keep side k.2
  let out:=fun k:Link=>if keep k then [k.1.y (k.1.used side k.2)] else []
  let pos:={k:Link//keep k=true}
  let who:=fun k:pos=>k.val.1.spin
  let idx:=fun k:pos=>half k.val.1.p.a (k.val.1.used side k.val.2,side)
  have num:Num (stream∘Subtype.val (p:=fun k=>keep k=true)) (fun k=>(idx k).val):=by
    have code:Num (stream∘Subtype.val (p:=fun k=>keep k=true)) (fun k=>(wire k.val.1.p.a (k.val.1.used side k.val.2)).val):=(number side).reindex Subtype.val
    cases side with
    | false=>exact (constant _ (tally 0)).tallyAdd (ChoiceGrid.multiply (constant _ (tally 2)) code)
    | true=>exact (constant _ (tally 1)).tallyAdd (ChoiceGrid.multiply (constant _ (tally 2)) code)
  have ends (k:pos):BitPath.endpoint k.val.1.p.q.host (k.val.1.used side k.val.2) side=k.val.1.site:=
    (k.val.1.endpoint side k.val.2).trans (congrArg BitPath.prior (of_decide_eq_true k.property))
  have live (k:pos):(who k).keep false (idx k)=true:=by
    change decide ((vertex k.val.1.p.a k.val.1.site).val=
      (k.val.1.p.left (half k.val.1.p.a (k.val.1.used side k.val.2,side))).val)=true
    rw [Job.left,Equiv.symm_apply_apply,ends];exact decide_eq_true rfl
  have bit_:=LocalSpin.port false who idx ((copy stream).first.reindex Subtype.val) num live
  have yes:Prints (stream∘Subtype.val (p:=fun k=>keep k=true)) (out∘Subtype.val):=by
    apply bit_.congr;intro k
    change [_]=(if keep k.val then [_] else [])
    rw [k.property];exact congrArg List.singleton (port_bit k.val.1.p k.val.1.site k.val.1.σ _ side (ends k)).symm
  have no:Prints (stream∘Subtype.val (p:=fun k=>keep k=false)) (out∘Subtype.val):=by
    apply (constant _ []).congr;intro k;change []=(if keep k.val then _ else _);rw [k.property];rfl
  exact ChoiceGrid.collect Query.raw _ _ (root_.then_ (oldE.reindex Query.p)) (chooseOn stream out keep (check side) yes no)

theorem kept {α:Type} (xs:List α) (f:α→Bool) (y:α→Bool):
    (xs.flatMap (fun x=>if f x then [y x] else []))=(xs.filter f).map y:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases h:f a <;>simp [h,ih]
theorem nothing {α:Type} (xs:List α) (f:α→Word) (h:∀i,f i=[]):xs.flatMap f=[]:=by simp [h]
theorem order (p:Query):p.word false++p.word true=ExtensionNetwork.portWord p.p.a.graph p.v p.ps:=by
  rcases p with ⟨p,c,v,σ⟩
  refine Fin.addCases (fun v=>?_) (fun v=>?_) v
  · let a:Query:=⟨p,c,Fin.castAdd p.a.graph.H v,σ⟩
    have no:a.word true=[]:=by
      apply nothing;intro i;have miss:ExtensionNetwork.endpoint p.a.graph i true≠a.v:=by
        intro eq_;have h:=congrArg Fin.val eq_;change p.a.graph.V+(p.a.graph.y i).val=v.val at h;have:=v.isLt;omega
      simp only [Query.keep,decide_eq_true_eq,ite_eq_right_iff];intro incident;exact False.elim (miss incident)
    change a.word false++a.word true=ExtensionNetwork.portWord _ (Fin.castAdd _ v) a.ps
    rw [no,List.append_nil,ExtensionNetwork.portWord,Fin.addCases_left]
    change a.word false=portTable p.a.graph.x v (fun i=>BitPath.inputBit p.q.host a.y i.val false)
    rw [port_table p.a.graph.x v (fun e=>BitPath.inputBit p.q.host a.y e false)];unfold Query.word NativeDfsNetwork.PortWords.word NativePhysicalSlots.slots;rw [kept]
    apply congrArg₂ List.map
    · funext e;exact a.input_bit false e
    · apply congrArg (List.filter · _);funext e
      simp only [Query.keep,ExtensionNetwork.endpoint,incidents,Fin.castAdd_inj,a]
  · let a:Query:=⟨p,c,Fin.natAdd p.a.graph.V v,σ⟩
    have no:a.word false=[]:=by
      apply nothing;intro i;have miss:ExtensionNetwork.endpoint p.a.graph i false≠a.v:=by
        intro eq_;have h:=congrArg Fin.val eq_;change (p.a.graph.x i).val=p.a.graph.V+v.val at h;have:=(p.a.graph.x i).isLt;omega
      simp only [Query.keep,decide_eq_true_eq,ite_eq_right_iff];intro incident;exact False.elim (miss incident)
    change a.word false++a.word true=ExtensionNetwork.portWord _ (Fin.natAdd _ v) a.ps
    rw [no,List.nil_append,ExtensionNetwork.portWord,Fin.addCases_right]
    change a.word true=portTable p.a.graph.y v (fun i=>BitPath.inputBit p.q.host a.y i.val true)
    rw [port_table p.a.graph.y v (fun e=>BitPath.inputBit p.q.host a.y e true)];unfold Query.word NativeDfsNetwork.PortWords.word NativePhysicalSlots.slots;rw [kept]
    apply congrArg₂ List.map
    · funext e;exact a.input_bit true e
    · apply congrArg (List.filter · _);funext e
      simp only [Query.keep,ExtensionNetwork.endpoint,incidents,Fin.natAdd_inj,a]
theorem ordinary:Prints Query.raw (fun p=>ExtensionNetwork.portWord p.p.a.graph p.v p.ps):=
  ((gather false).append (gather true)).congr order

end Paper7.NormalBarrier.BinaryPath.PriorPorts
#print axioms Paper7.NormalBarrier.BinaryPath.PriorPorts.ordinary
