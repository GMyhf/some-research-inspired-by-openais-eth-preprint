import Paper7.MainUniformNodeCorrect
import Paper7.MainUniformReverseWeights

/-! A signed raw incidence table with optional primary input names per
variable value. Each absent name denotes weight one. The common precision
is derived from the two coefficient constructions inside the printer. -/
noncomputable section
namespace Paper7.MainUniform.MarkedIncidence
open Postfix JetCompilation JetTerms Scope GroupTerms SignedLiteral NativeDfsControl NativeDfsControl.Files Numbers

def name {m:ℕ} (v:Option (Fin m)):ℕ:=v.elim 0 Fin.val
def entry {m:ℕ} (v:Option (Fin m)):Word:=pair [v.isSome] (tally (name v))
def marker {m:ℕ} (w:ℕ) (v:Option (Fin m)):Arg:=if v.isSome then .input (name v) else SignedLiteral.arg w 1 1
theorem good {m:ℕ} (w B:ℕ) (v:Option (Fin m)) (width:2≤w) (room:m≤2^B):LeafOK B w m (marker w v):=by
  cases v with
  | none=>exact SignedLiteral.legal _ _ _ _ _ (small _ width (by decide)) (by decide)
  | some i=>exact ⟨i.isLt.trans_le room,i.isLt⟩

theorem mark_ {α:Type} {s:α→Word} {m w:α→ℕ} (v:(x:α)→Option (Fin (m x))) (pos:∀x,0<w x) (width:N s w)
    (port:Computes s (fun x=>entry (v x))):Computes s (fun x=>(marker (w x) (v x)).file):=by
  have z:=Taylor.one_ s w pos width
  apply (Loops.choose port.first ((constant s [false]).computes.both port.second) (SignedLiteral.arg_ z z)).congr
  intro x;unfold marker;split_ifs <;>rfl

structure Source where
  c : Scope.Bounded
  m : ℕ
  lo : ℕ
  k : ℕ
  q : ℕ
  sign : Fin c.I→Bool
  pin : Fin c.V→Bool→Option (Fin m)
  interval : lo+k≤c.Q
namespace Source
def title (p:Source):Fin 4→ℕ:=![p.m,p.lo,p.k,p.q]
def record (p:Source) (v:Fin p.c.V):Word:=pair (entry (p.pin v false)) (entry (p.pin v true))
def input (p:Source):Word:=pair p.c.raw (pair (tuple p.title) (pair (List.ofFn p.sign) (Records.serial (List.ofFn p.record))))
def J (p:Source):ℕ:=p.q+1
def H (p:Source):ℕ:=HermiteEmitter.outputWidth p.c.Q p.J p.c.Q*p.J
def W (p:Source):ℕ:=Walk.precision p.c.Q+p.H
theorem rroom (p:Source):Walk.precision p.c.Q≤p.W:=Nat.le_add_right ..
theorem hroom (p:Source):p.H≤p.W:=Nat.le_add_left ..
theorem wide (p:Source):2≤p.W:=(Nat.le_add_left 2 _).trans p.rroom
def d (p:Source):GroupTerms.Data p.c:=⟨p.J,p.W,p.sign,fun v b=>marker p.W (p.pin v b),p.rroom⟩
def node (p:Source) (t:Fin p.c.Q):NodeTerms.Node:=⟨p.c,p.lo,p.k,p.q,t,p.d,p.interval,rfl⟩
def reverse (p:Source) (t:Fin p.c.Q):ReverseWeights.Row:=⟨p.c.Q,p.q,t,p.W,p.hroom⟩
def start (p:Source):Fin p.c.Q:=⟨0,p.c.nodes⟩
def warm (p:Source):NodeTerms.Node:=p.node p.start

theorem arg (j:Fin 4):N input (fun p=>p.title j):=(copy input).computes.second.first.then_ (tuple_field title j).computes
theorem raw:Computes input (fun p=>p.c.raw):=(copy input).computes.first
theorem size (j:Fin 7):N input (fun p=>p.c.input.dims j):=Input.arg input (fun p=>p.c.input) raw j
theorem order_:N input J:=plus (arg 3) (const input 1)
def scalarQ (p:Source):Hermite.Query:=⟨p.c.Q,p.J,p.start,⟨0,Nat.succ_pos _⟩⟩
theorem hbits:N input H:=by
  have hdr:Computes input (Hermite.header∘scalarQ):=(size 3).both (order_.both ((const input 0).both (const input 0)))
  exact hdr.then_ (Hermite.width_.computes.reindex scalarQ)
theorem word:N input W:=plus (Walk.precision_ input _ (size 3)) hbits
abbrev Item:=Σp:Source,Fin p.c.V
def src (a:Item):Word:=pair a.1.input (tally a.2.val)
theorem root:Computes src (input∘Sigma.fst):=(copy src).computes.first
theorem ports:Computes src (fun a=>a.1.record a.2):=by
  let xs:=fun a:Item=>List.ofFn a.1.record
  let idx:=fun a:Item=>(⟨a.2.val,by simpa only [xs,List.length_ofFn] using a.2.isLt⟩:Fin (xs a).length)
  apply (Records.get_ src xs idx root.second.second.second (copy src).computes.second).congr
  intro a;simp only [xs,idx,List.getElem_ofFn]
theorem entries:Computes src (fun a=>a.1.d.ports a.2):=by
  have w:=root.then_ (word.reindex Sigma.fst)
  have pos (a:Item):0<a.1.W:=Nat.zero_lt_two.trans_le a.1.wide
  exact (mark_ (fun a:Item=>a.1.pin a.2 false) pos w ports.first).both (mark_ (fun a:Item=>a.1.pin a.2 true) pos w ports.second)
theorem metadata:Computes input (fun p=>p.d.file):=
  (order_.both word).both ((copy input).computes.second.second.first.both (Records.table input (fun p=>p.c.V) (fun p=>p.d.ports) (size 0) entries))
theorem firstNode:Computes input (NodeTerms.Node.input∘warm):=
  raw.both (((arg 1).both ((arg 2).both ((arg 3).both ((const input 0).both (constant input []).computes)))).both metadata)
def bill (p:Source):ℕ:=p.input.length+p.warm.bill
def padded (p:Source):Word:=pair p.warm.prepared p.input
theorem pay (p:Source):p.input.length≤p.bill:=Nat.le_add_right ..
theorem prepared:WorkTape.Priced bill input padded:=by
  have a:=WorkTape.accounted firstNode pay
  have b:WorkTape.Priced bill (NodeTerms.Node.input∘warm) (NodeTerms.Node.prepared∘warm):=
    WorkTape.enlarge (WorkTape.on_ NodeTerms.Node.paid warm) (fun _=>Nat.le_add_left ..)
  exact WorkTape.preserve (WorkTape.after a b) pay
end Source
end Paper7.MainUniform.MarkedIncidence
#print axioms Paper7.MainUniform.MarkedIncidence.Source.prepared
#print axioms Paper7.MainUniform.MarkedIncidence.Source.metadata
