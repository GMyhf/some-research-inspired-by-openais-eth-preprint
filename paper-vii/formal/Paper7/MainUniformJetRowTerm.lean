import Paper7.MainUniformJetTerms
import Paper7.MainUniformTupleRepresentatives

/-! The source compiler's incidence argument. Actual membership bits select
the evaluation mask at order zero and the correction mask at higher orders. -/
noncomputable section
namespace Paper7.MainUniform.RowTerm
open Postfix JetCompilation JetTerms Scope NativeDfsControl NativeDfsControl.Files Numbers NativeBinary SignedLiteral
open Polynomial MainLayout PhysicalChart
open scoped BigOperators Polynomial

theorem magnitude (p:Physical.Query):2*p.numerator.natAbs<2^p.W ∧ 2*p.denominator.natAbs<2^p.W:=by
  letI : NeZero p.c.Q:=⟨Nat.ne_of_gt p.c.nodes⟩
  have point:|(p.t:ℤ)|≤p.c.Q:=by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast p.node.isLt
  exact ⟨Physical.Query.signed_fit _ _ (physical_height p.c.packing p.t point p.lo p.k p.interval p.i p.v p.j),
    Physical.Query.signed_fit _ _ (PhysicalWord.denominator_height p.c.Q p.k ((Nat.le_add_left _ _).trans p.interval))⟩

structure Axis where
  q : RowArgument.Query
  J : ℕ
  W : ℕ
  room : q.W≤W
namespace Axis
def atOrder (p:Axis) (j:ℕ):RowArgument.Query:={p.q with j:=j}
def width (p:Axis):2≤p.W:=(Nat.le_add_left 2 _).trans p.room
def file (p:Axis):Word:=pair (tuple (k:=2) ![p.J,p.W]) p.q.file
def leaf (p:Axis) (v:Fin p.q.c.V) (j:Fin p.J):Arg:=
  let t:=p.atOrder j.val
  if t.enabled v then SignedLiteral.arg p.W (t.entry v).numerator (t.entry v).denominator else zeroArg p.W
def term_ (p:Axis):Term p.J:=Term.folded false (scalar p.J p.W 0) (List.ofFn (fun v:Fin p.q.c.V=>Term.atom (p.leaf v)))
theorem leaf_value {S:Type} [CommRing S] [Algebra ℚ S] (p:Axis) (x:ℕ→S) (v:Fin p.q.c.V) (j:Fin p.J):
    atomValue p.W x (p.leaf v j)=algebraMap ℚ S ((p.atOrder j.val).actual v):=by
  let t:=p.atOrder j.val;let a:=t.entry v
  have cap:2^a.W≤2^p.W:=Nat.pow_le_pow_right (by decide) p.room
  have n:=magnitude a
  by_cases hit:t.enabled v
  · rw [leaf,if_pos hit,SignedLiteral.value _ _ _ _ (n.1.trans_le cap) (n.2.trans_le cap)]
    change _=algebraMap ℚ S (if t.enabled v then a.fraction else 0)
    rw [if_pos hit,Physical.Query.fraction,a.decoded.1,a.decoded.2]
  · change atomValue p.W x (if t.enabled v then _ else zeroArg p.W)=_
    rw [if_neg hit,zero_arg _ _ p.width]
    change _=algebraMap ℚ S (if t.enabled v then _ else 0);rw [if_neg hit,map_zero]

theorem exact {S:Type} [CommRing S] [Algebra ℚ S] (p:Axis) (x:ℕ→S):
    Same p.J (meaning p.W x p.term_) (p.q.target.map (algebraMap ℚ S)):=by
  intro j
  have z:=scalar_eval (J:=p.J) p.W 0 x p.width (by decide) j
  rw [term_,fold_add,List.map_ofFn,List.sum_ofFn,coeff_add,finset_sum_coeff,z]
  simp only [Int.cast_zero,map_zero,coeff_zero,zero_add,Function.comp_apply,meaning,atom_coeff,leaf_value,coeff_map,←map_sum]
  exact congrArg (algebraMap ℚ S) ((p.atOrder j.val).matches_arg)

theorem good (B m:ℕ) (p:Axis):valid B p.W m p.term_:=by
  apply fold_ok _ _ _ _ _ _ (scalar_ok _ _ _ p.width _)
  intro t member;obtain ⟨v,rfl⟩:=List.mem_ofFn.mp member
  intro j;dsimp only [leaf]
  split
  · rename_i h
    let a:=(p.atOrder j.val).entry v
    have cap:2^a.W≤2^p.W:=Nat.pow_le_pow_right (by decide) p.room
    exact SignedLiteral.legal _ _ _ _ _ ((magnitude a).2.trans_le cap) (a.decoded.2 ▸ a.exact_value.1.ne')
  · exact SignedLiteral.legal _ _ _ _ _ (SignedLiteral.small _ p.width (by decide)) (by decide)

theorem param (i:Fin 2):N file (fun p=> ![p.J,p.W] i):=(copy file).computes.first.then_ (tuple_field (fun p:Axis=> ![p.J,p.W]) i).computes
abbrev Col:=Σp:Axis,Fin p.q.c.V
def colsrc (z:Col):Word:=pair z.1.file (tally z.2.val)
abbrev Entry:=Σv:Col,Fin v.1.J
def src (e:Entry):Word:=pair (colsrc e.1) (tally e.2.val)
def axis (e:Entry):Axis:=e.1.1
def old (e:Entry):=e.1.1.q
def ask (e:Entry):RowArgument.Query:=(axis e).atOrder e.2.val
def job (e:Entry):Physical.Query:=(ask e).entry e.1.2
def key (e:Entry):RowArgument.Query.Item:=⟨ask e,e.1.2⟩
theorem original_:Computes src (Axis.file∘axis):=(copy src).computes.first.first
theorem root_:Computes src (RowArgument.Query.file∘old):=original_.second
theorem ticket:Computes src (RowArgument.Query.src∘key):=by
  have dims (j:Fin 5):N src (fun e=>(old e).dims j):=root_.then_ ((RowArgument.Query.arg j).reindex old)
  have pack:= (dims 0).both ((dims 1).both ((dims 2).both ((copy src).computes.second.both ((dims 4).both (constant src []).computes))))
  exact (root_.first.both (pack.both root_.second.second)).both (copy src).computes.first.second

theorem leaf_:Computes src (fun e=>((axis e).leaf e.1.2 e.2).file):=by
  have actual:=ticket.then_ (RowArgument.Query.entry_file.reindex key)
  have n:=actual.then_ (Physical.Query.num.reindex job)
  have d:=actual.then_ (Physical.Query.den.reindex job)
  have w:=actual.then_ (Physical.Query.width.reindex job)
  have big:N src (fun e=>(axis e).W):=original_.then_ ((param 1).reindex axis)
  have pos (e:Entry):0<(job e).W:=Walk.precision_pos _
  have nn:=resize (Physical.Query.W∘job) (Axis.W∘axis) (Physical.Query.numerator∘job) pos (fun e=>(magnitude (job e)).1) w big n
  have dd:=resize (Physical.Query.W∘job) (Axis.W∘axis) (Physical.Query.denominator∘job) pos (fun e=>(magnitude (job e)).2) w big d
  have nz:=SignedLiteral.arg_ nn dd
  have z:=JetTerms.zero_ big (fun e=>(Nat.zero_lt_two.trans_le (axis e).width))
  apply (Loops.choose (ticket.then_ (RowArgument.Query.flag.reindex key)) nz z).congr;intro e
  dsimp only [Function.comp_apply,key,job,ask,leaf]
  split_ifs <;>rfl
theorem computed:Computes file (fun p=>p.term_.file):=by
  have data:= (copy file).computes.second
  have n:N file J:=param 0;have w:N file W:=param 1
  have v:=data.then_ (RowArgument.Query.vars_.reindex q)
  have col:Computes colsrc (fun z=>(Term.atom (z.1.leaf z.2)).file):=
    Postfix.atom_ colsrc (J∘Sigma.fst) _ ((copy colsrc).computes.first.then_ (n.reindex Sigma.fst)) leaf_
  exact Postfix.fold_ file J (fun p=>p.q.c.V) (fun _=>false) _ _ v (constant _ [false]).computes
    (blank n w (fun p=>Nat.zero_lt_two.trans_le p.width)) col
end Axis
end Paper7.MainUniform.RowTerm
#print axioms Paper7.MainUniform.RowTerm.Axis.computed
#print axioms Paper7.MainUniform.RowTerm.Axis.exact
