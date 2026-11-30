import Paper7.MainUniformGroupMarkerMachine

/-! A complete legal measurement box. The same nested finite loops print a
sum over original global words, a product over groups, and each group's
sum over its local masks. Every representative is selected on the raw tape. -/
noncomputable section
namespace Paper7.MainUniform.TupleTerms
open Postfix JetCompilation JetTerms Scope TupleScan ScanLayout GroupTerms
open NativeDfsControl NativeDfsControl.Files Numbers WorkTape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Run where
  base : TupleScan.Base
  d : Data base.c
  T : Finset (Fin base.c.V)
  interval : base.lo+base.k≤base.c.Q
namespace Run
def extra (p:Run):Word:=pair p.d.file (RowArgument.Query.mask p.T)
def input (p:Run):Word:=pair p.base.input p.extra
def file (p:Run):Word:=pair (tally p.base.cap) p.input
def bill (p:Run):ℕ:=p.input.length+p.base.cap
def one (p:Run):Term p.d.J:=scalar _ p.d.W 1
def zero (p:Run):Term p.d.J:=scalar _ p.d.W 0
def query (p:Run) (a:Fin p.base.total):TupleScan.Query:=⟨p.base,a⟩
def row (p:Run) (a:Fin p.base.total) (g:Fin p.base.c.r) (i:Fin ((p.query a).group g).total):GroupTerms.Work:=
  ⟨⟨p.query a,g,i⟩,p.d,p.T,p.interval⟩
def group (p:Run) (a:Fin p.base.total) (g:Fin p.base.c.r):Term p.d.J:=Term.folded false p.zero (List.ofFn (fun i=>(p.row a g i).term_))
def tuple (p:Run) (a:Fin p.base.total):Term p.d.J:=if (p.query a).ready then
  Term.folded true p.one (List.ofFn (p.group a)) else p.zero
def term_ (p:Run):Term p.d.J:=Term.folded false p.zero (List.ofFn p.tuple)

theorem width (p:Run):2≤p.d.W:=(Nat.le_add_left 2 _).trans p.d.room
theorem prepared:Priced bill input file:=by
  have z:=((copy input).computes.first).then_ (Base.exp_.reindex base)
  exact preserve (exponential input (fun p=>p.base.z) z) (fun _=>Nat.le_add_right ..)
theorem public_:Computes file (fun p=>p.base.padded):=(copy file).computes.first.both (copy file).computes.second.first
theorem orders:N file (fun p=>p.d.J):=(copy file).computes.second.second.first.first.first
theorem word:N file (fun p=>p.d.W):=(copy file).computes.second.second.first.first.second
theorem groups:N file (fun p=>p.base.c.r):=public_.second.then_ (Base.groups.reindex base)
theorem count:N file (fun p=>p.base.total):=public_.then_ (Base.volume.reindex base)
theorem zero_:Computes file (fun p=>p.zero.file):=blank orders word (fun p=>Nat.zero_lt_two.trans_le p.width)
theorem one_:Computes file (fun p=>p.one.file):=JetTerms.one orders word (fun p=>Nat.zero_lt_two.trans_le p.width)

abbrev At:=Σp:Run,Fin p.base.total
def src (a:At):Word:=pair a.1.file (tally a.2.val)
abbrev G:=Σa:At,Fin a.1.base.c.r
def gsrc (z:G):Word:=pair (src z.1) (tally z.2.val)
def q (a:At):TupleScan.Query:=a.1.query a.2
def pair_ (z:G):TupleScan.Query.At:=⟨q z.1,z.2⟩
theorem prev:Computes src (file∘Sigma.fst):=(copy src).computes.first
theorem qfile:Computes src (TupleScan.Query.source∘q):=(prev.then_ (public_.reindex Sigma.fst)).both (copy src).computes.second
theorem older:Computes gsrc (src∘Sigma.fst):=(copy gsrc).computes.first
theorem where_:Computes gsrc (TupleScan.Query.src∘pair_):=(older.then_ (qfile.reindex Sigma.fst)).both (copy gsrc).computes.second
theorem localCount:N gsrc (fun z=>((q z.1).group z.2).total):=(where_.then_ (TupleScan.Query.group_padded.reindex pair_)).first

abbrev Local:=Σz:G,Fin ((q z.1).group z.2).total
def localSrc (u:Local):Word:=pair (gsrc u.1) (tally u.2.val)
def work (u:Local):GroupTerms.Work:=u.1.1.1.row u.1.1.2 u.1.2 u.2
theorem physical:Computes localSrc (GroupTerms.Work.file∘work):=by
  have before:Computes localSrc (gsrc∘Sigma.fst):=(copy localSrc).computes.first
  have a:=before.then_ (where_.reindex Sigma.fst)
  have c:=a.first.both (a.second.both (copy localSrc).computes.second)
  exact c.both before.first.first.second.second
theorem grouped:Computes gsrc (fun z=>(z.1.1.group z.1.2 z.2).file):=by
  have z:=older.first.then_ (zero_.reindex (fun a:G=>a.1.1))
  exact Postfix.fold_ gsrc (fun z=>z.1.1.d.J) (fun z=>((q z.1).group z.2).total) (fun _=>false) _ _ localCount
    (constant gsrc [false]).computes z (physical.then_ (GroupTerms.Work.computed.reindex work))
theorem summed:Computes src (fun a=>(a.1.tuple a.2).file):=by
  have g:=prev.then_ (groups.reindex Sigma.fst)
  have product:=Postfix.fold_ src (fun a=>a.1.d.J) (fun a=>a.1.base.c.r) (fun _=>true) _ (fun a=>a.1.group a.2) g
    (constant src [true]).computes (prev.then_ (one_.reindex Sigma.fst)) grouped
  exact JetTerms.choose (qfile.then_ (TupleScan.Query.ready_.reindex q)) product (prev.then_ (zero_.reindex Sigma.fst))
theorem compiled:Computes file (fun p=>p.term_.file):=Postfix.fold_ file (fun p=>p.d.J) (fun p=>p.base.total)
  (fun _=>false) zero tuple count (constant file [false]).computes zero_ summed
theorem original:Priced bill input (fun p=>p.term_.file):=read_after prepared (fun _=>Nat.le_add_right ..) compiled
end Run
end Paper7.MainUniform.TupleTerms
#print axioms Paper7.MainUniform.TupleTerms.Run.original
