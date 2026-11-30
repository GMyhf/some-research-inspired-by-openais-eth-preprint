import Paper7.MainUniformCorrectionOrder
import Paper7.MainUniformPricePair

/-! The complete signed correction sum at one physical interpolation node.
The exact number of admissible records and the tuple work tape are both
constructed on the ordinary machine before they are used for iteration. -/
noncomputable section
namespace Paper7.MainUniform.NodeTerms
open Postfix JetCompilation JetTerms Scope GroupTerms TupleTerms WorkTape
open NativeDfsControl NativeDfsControl.Files Numbers
open scoped BigOperators Polynomial

structure Node where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  q : ℕ
  t : Fin c.Q
  d : GroupTerms.Data c
  interval : lo+k≤c.Q
  orders : d.J=q+1
namespace Node
def title (p:Node):Fin 4→ℕ:=![p.lo,p.k,p.q,p.t.val]
def input (p:Node):Word:=pair p.c.raw (pair (tuple p.title) p.d.file)
def table (p:Node):Corrections.Table:=⟨p.c.V,p.q,p.c.variable_pos⟩
def base (p:Node) (E:Finset (Fin p.c.V)):TupleScan.Base:=⟨p.c,p.lo,p.k,p.t,E⟩
def cap (p:Node):ℕ:=(p.base ∅).cap
def bill (p:Node):ℕ:=p.input.length+p.table.source.length+p.cap+p.table.C
def prepared (p:Node):Word:=pair (tally p.cap) (pair (tally p.table.C) p.input)
def correction (p:Node) (i:Fin p.table.C):=p.table.atRank i
def scan (p:Node) (i:Fin p.table.C):TupleTerms.Run:=⟨p.base (p.correction i).E,p.d,(p.correction i).T,p.interval⟩
def sign (p:Node) (i:Fin p.table.C):Term p.d.J:=if (p.correction i).negative then scalar _ p.d.W (-1) else scalar _ p.d.W 1
def summand (p:Node) (i:Fin p.table.C):Term p.d.J:=.binary true (p.sign i) (p.scan i).term_
def term_ (p:Node):Term p.d.J:=Term.folded false (scalar _ p.d.W 0) (List.ofFn p.summand)

theorem part (j:Fin 4):N input (fun p=>p.title j):=(copy input).computes.second.first.then_ (tuple_field title j).computes
theorem raw:Computes input (fun p=>p.c.raw):=(copy input).computes.first
theorem n:N input (fun p=>p.c.V):=Input.arg input (fun p=>p.c.input) raw 0
theorem table_:Computes input (Corrections.Table.source∘table):=n.both (part 2)

theorem emptyMask {α:Type} {s:α→Word} (V:α→ℕ) (n_:N s V):Computes s (fun x=>RowArgument.Query.mask (∅:Finset (Fin (V x)))):=by
  apply (n_.then_ (substitute _ (fun _=>[false])).computes).congr
  intro x;simp [RowArgument.Query.mask,tally,←List.map_eq_flatMap]
theorem base_:Computes input (fun p=>(p.base ∅).input):=
  raw.both (((part 0).both ((part 1).both ((part 3).both (constant input []).computes))).both (emptyMask _ n))
theorem budget (p:Node):p.input.length≤p.bill:=by unfold bill;omega
theorem paid:Priced bill input prepared:=by
  let z:=fun p:Node=>(p.base ∅).z
  have exp:N input z:=base_.then_ (TupleScan.Base.exp_.reindex (fun p:Node=>p.base ∅))
  have pad:Priced bill input (fun p=>tally p.cap):=enlarge (exponential input z exp) (fun p=>by change p.input.length+p.cap≤p.bill;unfold bill;omega)
  have qr:Priced bill (Corrections.Table.source∘table) (fun p=>tally p.table.C):=enlarge (on_ Corrections.Table.quota table)
    (fun p=>by change p.table.source.length+p.table.C≤p.bill;unfold bill;omega)
  have c:=after (accounted table_ budget) qr
  exact together pad (preserve c budget) budget
theorem old:Computes prepared input:=(copy prepared).computes.second.second
theorem height:N prepared (fun p=>p.d.J):=old.second.second.first.first
theorem width_:N prepared (fun p=>p.d.W):=old.second.second.first.second
theorem width (p:Node):2≤p.d.W:=(Nat.le_add_left 2 _).trans p.d.room
theorem count:N prepared (fun p=>p.table.C):=(copy prepared).computes.second.first

abbrev Item:=Σp:Node,Fin p.table.C
def src (v:Item):Word:=pair v.1.prepared (tally v.2.val)
def key (v:Item):Corrections.Query:=v.1.correction v.2
def job (v:Item):TupleTerms.Run:=v.1.scan v.2
theorem ctx:Computes src (prepared∘Sigma.fst):=(copy src).computes.first
theorem source_:Computes src (input∘Sigma.fst):=ctx.second.second
theorem params (i:Fin 4):N src (fun v=>v.1.title i):=source_.then_ ((part i).reindex Sigma.fst)
theorem entry:Computes src (Corrections.Query.file∘key):=by
  have h:=source_.then_ (table_.reindex Sigma.fst)
  have w:=h.then_ (Corrections.Table.width.reindex (fun v:Item=>v.1.table))
  have i:=Words.nat_word src (Corrections.Query.w∘key) (fun v=>v.2.val) (fun v=>v.2.isLt.trans v.1.table.capacity) w (copy src).computes.second
  apply (h.first.both (h.second.both i)).congr;intro v;simp only [Function.comp_apply,Int.cast_natCast];rfl
theorem inputs:Computes src (TupleTerms.Run.file∘job):=by
  have em:=entry.then_ (Corrections.Query.eMask.reindex key)
  have tm:=entry.then_ (Corrections.Query.tMask.reindex key)
  have d:=source_.second.second
  have head:= (params 0).both ((params 1).both ((params 3).both (constant src []).computes))
  have baseIn:=source_.first.both (head.both em)
  exact ctx.first.both (baseIn.both (d.both tm))
theorem item:Computes src (fun v=>(v.1.summand v.2).file):=by
  have n:=ctx.then_ (height.reindex Sigma.fst)
  have w:=ctx.then_ (width_.reindex Sigma.fst)
  have pos (v:Item):0<v.1.d.W:=Nat.zero_lt_two.trans_le v.1.width
  have sign_:=JetTerms.choose (entry.then_ (Corrections.Query.neg_.reindex key)) (JetTerms.neg n w pos) (JetTerms.one n w pos)
  exact Postfix.binary_ src (fun v=>v.1.d.J) (fun _=>true) _ _ (constant src [true]).computes sign_ (inputs.then_ (TupleTerms.Run.compiled.reindex job))
theorem compiled:Computes prepared (fun p=>p.term_.file):=
  Postfix.fold_ prepared (fun p=>p.d.J) (fun p=>p.table.C) (fun _=>false) _ summand count (constant prepared [false]).computes
    (blank height width_ (fun p=>Nat.zero_lt_two.trans_le p.width)) item
theorem original:Priced bill input (fun p=>p.term_.file):=read_after paid budget compiled
end Node
end Paper7.MainUniform.NodeTerms
#print axioms Paper7.MainUniform.NodeTerms.Node.paid
#print axioms Paper7.MainUniform.NodeTerms.Node.original
