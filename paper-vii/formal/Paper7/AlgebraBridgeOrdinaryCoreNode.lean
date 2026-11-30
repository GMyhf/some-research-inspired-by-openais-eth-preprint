import Paper7.AlgebraBridgeOrdinaryCorePlan
import Paper7.AlgebraBridgeOrdinaryEvents

/-! A real bridge instruction either returns a numerical factor, asks
its actual unresolved graph, or descends into its two actual children.
The input contains the graph only; no plan or certificate is supplied. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Query Plan)

def query (p:Endpoint):Query:=⟨p.query.graph.n,p.query.graph.edge,p.query.first,p.query.second⟩
def finish (p:Endpoint):Option ℕ→Plan
  | none=>PermissionBridgeQuery.ask (query p)
  | some k=>PermissionBridgeQuery.known k

theorem query_value (p:Endpoint):PermissionBridgeQuery.value (query p)=p.count:=rfl

def replySource (p:Endpoint×Option ℕ):Word:=pair p.1.raw (reply (width p.1.total) p.2)

theorem ask_file:Computes Endpoint.raw (fun p=>word p.total (PermissionBridgeQuery.ask (query p))):=by
  have one:Computes Endpoint.raw (fun p=>NativeBinary.encode (width p.total)
      (1:FinitePrecision.Word (width p.total))):=by
    apply (Words.nat_word Endpoint.raw (fun p=>width p.total) (fun _=>1)
      (fun p=>(Nat.le_add_left 1 p.total).trans_lt (width_large p.total))
      Endpoint.width_file (const Endpoint.raw 1)).congr
    intro p;simp
  apply (one.both ((copy Endpoint.raw).second.tag true).computes).congr
  intro p
  simp only [word,PermissionBridgeQuery.ask,requestWord,Option.isSome_some,Option.elim_some,Nat.cast_one]
  rfl

theorem reply_file:Computes replySource (fun p=>word p.1.total (finish p.1 p.2)):=by
  have flag:Prints replySource (fun p=>[p.2.isSome]):=(copy replySource).second.then_
    (NativeDfsLeaf.MaskFile.takeBit (fun p:Endpoint×Option ℕ=>p.2.isSome)
      (fun p=>NativeBinary.encode (width p.1.total) ((p.2.getD 0):FinitePrecision.Word (width p.1.total))))
  let L:=fun p:Endpoint=>(p,(none:Option ℕ))
  let R:=fun p:Endpoint×ℕ=>(p.1,some p.2)
  apply Computes.partition replySource (fun p=>word p.1.total (finish p.1 p.2))
    (fun p=>p.2.isSome) flag L R
  · exact (copy (replySource ∘ L)).first.computes.then_ ask_file
  · have payload:Prints (replySource ∘ R) (fun p=>NativeBinary.encode (width p.1.total)
        (p.2:FinitePrecision.Word (width p.1.total))):=
      (copy (replySource ∘ R)).second.then_ (dropOne (fun _:Endpoint×ℕ=>true)
        (fun p=>NativeBinary.encode (width p.1.total) (p.2:FinitePrecision.Word (width p.1.total))))
    exact (payload.both (constant (replySource ∘ R) [false])).computes
  · rintro ⟨p,v⟩
    cases v with
    | none=>exact .inl ⟨p,rfl,rfl⟩
    | some k=>exact .inr ⟨(p,k),rfl,rfl⟩

def stepEvent (p:Endpoint):Action→Event
  | .finish v=>.complete (word p.total (finish p v))
  | .fork l r=>.descend (fresh l) (fresh r)
def actionSource (p:Endpoint×Action):Word:=pair p.1.raw (p.2.word p.1.total)

theorem action_file:Computes actionSource (fun p=>(stepEvent p.1 p.2).code):=by
  have instr:Prints actionSource (fun p=>p.2.forked::p.2.payload p.1.total):=
    (copy actionSource).second.congr (fun p=>action_word p.1.total p.2)
  have flag:=instr.then_ (NativeDfsLeaf.MaskFile.takeBit (fun p:Endpoint×Action=>p.2.forked)
    (fun p=>p.2.payload p.1.total))
  let L:=fun p:Endpoint×Option ℕ=>(p.1,Action.finish p.2)
  let R:=fun p:Endpoint×Endpoint×Endpoint=>(p.1,Action.fork p.2.1 p.2.2)
  apply Computes.partition actionSource (fun p=>(stepEvent p.1 p.2).code)
    (fun p=>p.2.forked) flag L R
  · have original_:= (copy (actionSource ∘ L)).first
    have value:Prints (actionSource ∘ L) (fun p=>reply (width p.1.total) p.2):=
      (copy (actionSource ∘ L)).second.then_ (dropOne (fun _:Endpoint×Option ℕ=>false)
        (fun p=>reply (width p.1.total) p.2))
    exact (original_.both value).computes.then_ reply_file |>.then_
      ((copy (fun p:Endpoint×Option ℕ=>word p.1.total (finish p.1 p.2))).tag true).computes
  · have parts:Prints (actionSource ∘ R) (fun p=>pair p.2.1.raw p.2.2.raw):=
      (copy (actionSource ∘ R)).second.then_ (dropOne (fun _:Endpoint×Endpoint×Endpoint=>true)
        (fun p=>pair p.2.1.raw p.2.2.raw))
    exact (((parts.first.tag false).both (parts.second.tag false)).tag true |>.tag false).computes
  · rintro ⟨p,a⟩
    cases a with
    | finish v=>exact .inl ⟨(p,v),rfl,rfl⟩
    | fork l r=>exact .inr ⟨(p,l,r),rfl,rfl⟩

theorem entry_file:Computes fresh (fun p=>(stepEvent p p.inspect).code):=by
  have body:Computes fresh Endpoint.raw:=(dropOne (fun _:Endpoint=>false) Endpoint.raw).computes
  have step:=body.then_ Endpoint.original_node
  exact (body.both step).then_ (action_file.reindex (fun p:Endpoint=>(p,p.inspect)))

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.action_file
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.entry_file
