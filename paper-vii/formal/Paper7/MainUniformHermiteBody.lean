import Paper7.MainUniformHermiteWires
import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsFileSplit

/-! Bare Q,J to the complete serialized Hermite DAG. The fixed program
derives the multiplication input, the preceding accumulator, the product
wire and the rational pair of every gate. -/
noncomputable section
namespace Paper7.MainUniform.Hermite.Layer
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation

def Grid.source (g:Grid):Word:=pair (tally g.Q) (tally g.J)
def Grid.schema (g:Grid):Word:=pair (tally g.size) (pair (tally (2*g.size+1)) (pair (tally g.B) (tally g.W)))
def Grid.output (g:Grid):Word:=pair g.schema (wire g.B (rows g g.size))
abbrev Index:=Σg:Grid,Fin g.size
def request (a:Index):Word:=pair a.1.source (tally a.2.val)

theorem begin_query:Prints Grid.source (header∘Grid.first):=by
  have q:Prints Grid.source (fun g=>tally g.Q):=(copy Grid.source).first
  have h:Prints Grid.source (fun g=>tally g.J):=(copy Grid.source).second
  exact q.both (h.both ((constant _ []).both (constant _ [])))

theorem multiply_tallies {α:Type} {src:α→Word} {u v:α→ℕ}
    (a:Prints src (fun p=>tally (u p))) (b:Prints src (fun p=>tally (v p))):
    Prints src (fun p=>tally (u p*v p)):=by
  let env:=fun p=>![u p,v p]
  apply (term src (by decide:2≤252) env (fun i=>by fin_cases i;exact a;exact b) ((Term.var 0).times (.var 1))).congr
  intro p;rw [Term.times_value];rfl

theorem size_:Prints Grid.source (fun g=>tally g.size):=
  multiply_tallies (copy Grid.source).first (copy Grid.source).second

theorem query_header:Prints request (fun a=>header (a.1.query a.2.val)):=by
  have hdr:Prints request (Grid.source∘Sigma.fst):=(copy request).first
  have q:Prints request (fun a=>tally a.1.Q):=hdr.first
  have j:Prints request (fun a=>tally a.1.J):=hdr.second
  have addr:Prints request (fun a=>tally a.2.val):=(copy request).second
  have i:=NativePublicNumbers.quotient_from request (fun a=>a.2.val) (fun a=>a.1.J) (fun a=>a.1.orders) addr j
  have prod:=multiply_tallies i j
  have rest:Prints request (fun a=>tally (a.2.val%a.1.J)):=((addr.both prod).then_ (difference _ _)).congr (by
    intro a;simp only [tally,List.length_replicate]
    have e:=Nat.mod_add_div a.2.val a.1.J
    rw [Nat.mul_comm a.1.J] at e
    apply congrArg (fun k=>List.replicate k true);omega)
  have ix:Prints request (fun a=>tally (a.2.val/a.1.J%a.1.Q)):=i.congr (by
    intro a;rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul a.1.orders).mpr a.2.isLt)])
  exact q.both (j.both (ix.both rest))

theorem schema_file:Prints Grid.source Grid.schema:=by
  have b:=begin_query.then_ (address_width.reindex Grid.first)
  have w:=begin_query.then_ (width_.reindex Grid.first)
  exact size_.both ((size_.tallyTimes 2).successor.both (b.both w))

theorem compiled:Computes Grid.source Grid.output:=by
  let work:=fun a:Index=>a.1.query a.2.val
  have step:=query_header.computes.then_ (output_block.reindex work)
  let record_:=fun (g:Grid) (i:ℕ)=>wire g.B (block (g.query i))
  have emitted:Computes (fun g=>pair g.source (tally g.size)) (fun g=>NativeDfsBatch.collected (record_ g) g.size):=
    Computes.batch Grid.source Grid.size record_ (fun g=>Nat.mul_pos g.nodes g.orders) step
  have entries:=((copy Grid.source).both size_).computes.then_ emitted
  have literals:=begin_query.then_ (preamble.reindex Grid.first)
  have seed_:Prints Grid.source (fun g=>(seed g.W).bytes g.B):=by
    apply ((((constant Grid.source [false,true]).append literals).append (constant _ [true])).append literals).congr
    intro g
    simp only [seed,zero,Dag.Row.bytes,Dag.Atom.bytes,Function.comp_apply,List.cons_append,List.nil_append,List.append_assoc,Grid.W]
  have all_:Computes Grid.source (fun g=>wire g.B (rows g g.size)):=by
    apply (seed_.computes.append entries).congr;intro g
    simp only [wire,rows,List.flatMap_cons,List.flatMap_assoc,NativeDfsBatch.collected,record_]
  exact schema_file.computes.both all_

end Paper7.MainUniform.Hermite.Layer
#print axioms Paper7.MainUniform.Hermite.Layer.query_header
#print axioms Paper7.MainUniform.Hermite.Layer.compiled
