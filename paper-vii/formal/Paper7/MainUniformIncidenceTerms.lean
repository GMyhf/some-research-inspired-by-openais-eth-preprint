import Paper7.MainUniformMarkedIncidence
import Paper7.MainUniformJetFile

/-! Assemble all nodes once, then lower the common truncated expression to
its fully addressed scalar gate stream. The final gate is its selected
top coordinate, including all Hermite contributions and all deletions. -/
noncomputable section
namespace Paper7.MainUniform.MarkedIncidence.Source
open Postfix JetCompilation JetTerms Scope GroupTerms NodeTerms WorkTape
open NativeDfsControl NativeDfsControl.Files Numbers
open scoped BigOperators Polynomial

def weighted (p:Source) (t:Fin p.c.Q):Term p.J:=.binary true (p.node t).term_ (p.reverse t).term_
def term_ (p:Source):Term p.J:=Term.folded false (scalar _ p.W 0) (List.ofFn p.weighted)
def B (p:Source):ℕ:=Nat.clog 2 (p.m+p.term_.count*stride p.J+1)
theorem room (p:Source):p.m+p.term_.count*stride p.J+1≤2^p.B:=Nat.le_pow_clog (by decide) _
theorem valid_ (p:Source):valid p.B p.W p.m p.term_:=by
  have pr:p.m≤2^p.B:=by have h:=p.room;omega
  have ports (v:Fin p.c.V) (b:Bool):LeafOK p.B p.W p.m (p.d.marker v b):=MarkedIncidence.good p.W p.B _ p.wide pr
  apply fold_ok _ _ _ _ _ _ (scalar_ok _ _ _ p.wide 0)
  intro e he;obtain ⟨t,rfl⟩:=List.mem_ofFn.mp he
  exact ⟨(p.node t).valid_ p.B p.m ports,(p.reverse t).good p.B p.m⟩

theorem full (p:Source):base p.J (0+p.term_.count)≤2^p.B:=by
  have h:=p.room;unfold base;rw [Nat.zero_add];omega

def job (p:Source):Writer.Job:=⟨p.J,p.W,p.B,p.m,0,p.term_,p.wide,p.full,p.valid_⟩
def program (p:Source):List Dag.Row:=JetCompilation.program p.W 0 p.term_
def output (p:Source):Word:=p.job.output

abbrev At:=Σp:Source,Fin p.c.Q
def ask (x:At):Word:=pair x.1.padded (tally x.2.val)
def nodeAt (x:At):Node:=x.1.node x.2
def weightAt (x:At):ReverseWeights.Row:=x.1.reverse x.2
theorem raw_:Computes ask (input∘Sigma.fst):=(copy ask).computes.first.second
theorem warm_:Computes ask (fun x=>x.1.warm.prepared):=(copy ask).computes.first.first
theorem inside:Computes ask (Node.prepared∘nodeAt):=by
  have ordinal_:= (copy ask).computes.second
  have part_ (j:Fin 4):N ask (fun x=>x.1.title j):=raw_.then_ ((arg j).reindex Sigma.fst)
  have params:= (part_ 1).both ((part_ 2).both ((part_ 3).both (ordinal_.both (constant ask []).computes)))
  have input_:=raw_.first.both (params.both warm_.second.second.second.second)
  exact warm_.first.both (warm_.second.first.both input_)
theorem weight_file:Computes ask (ReverseWeights.Row.file∘weightAt):=by
  have Q:=raw_.then_ ((size 3).reindex Sigma.fst);have q:=raw_.then_ ((arg 3).reindex Sigma.fst)
  exact Q.both (q.both ((copy ask).computes.second.both ((raw_.then_ (word.reindex Sigma.fst)).both (constant ask []).computes)))
theorem each:Computes ask (fun x=>(x.1.weighted x.2).file):=
  Postfix.binary_ ask (J∘Sigma.fst) (fun _=>true) _ _ (constant ask [true]).computes
    (inside.then_ (Node.compiled.reindex nodeAt)) (weight_file.then_ (ReverseWeights.Row.computed.reindex weightAt))
theorem expression:Computes padded (fun p=>p.term_.file):=by
  have original:Computes padded input:=(copy padded).computes.second
  have z:=blank (original.then_ order_) (original.then_ word) (fun p=>Nat.zero_lt_two.trans_le p.wide)
  exact Postfix.fold_ padded J (fun p=>p.c.Q) (fun _=>false) _ weighted (original.then_ (size 3)) (constant padded [false]).computes z each

def frame (p:Source):Word:=pair p.term_.file p.input
theorem plan:Priced bill input frame:=preserve (read_after prepared pay expression) pay
theorem writer:Computes frame (Writer.Job.file∘job):=by
  have input_:Computes frame input:=(copy frame).computes.second
  have code:Computes frame (fun p=>p.term_.file):=(copy frame).computes.first
  have m:=input_.then_ (arg 0);have j:=input_.then_ order_;have w:=input_.then_ word
  have num:N frame (fun p=>p.m+p.term_.count*stride p.J+1):=plus (plus m (Numbers.mul code.first (Writer.stride_ j))) (const frame 1)
  have b:=Schedule.log_ frame _ (fun _=>Nat.succ_pos _) num
  exact (j.both (w.both (b.both (m.both ((const frame 0).both (constant frame []).computes))))).both code
theorem compiled:Priced bill input output:=read_after plan pay (writer.then_ (Writer.Job.computed.reindex job))
theorem last (p:Source):reg p.J (0+p.term_.count-1) p.q+1=p.program.length:=by
  rw [program,program_length]
  have positive:=p.term_.positive
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [hn,J,reg,anchor,base,stride,line,Nat.succ_mul,Nat.zero_add,Nat.succ_sub_one,Nat.zero_mul]
  omega
end Paper7.MainUniform.MarkedIncidence.Source
#print axioms Paper7.MainUniform.MarkedIncidence.Source.compiled
#print axioms Paper7.MainUniform.MarkedIncidence.Source.last
