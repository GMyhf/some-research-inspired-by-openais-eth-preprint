import Paper7.DegreeThreePlaneBatch

/-! On an existing graph and k actual crossbar addresses a single
ordinary machine prints its 2k+1 measured instructions, runs every
split and ladder, and returns the complete enlarged incidence file. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Batch
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
attribute [local irreducible] Computes Prints
def splitChunk (a:ℕ):Word:=(Op.single a).chunk
def linkChunk (a b:ℕ):Word:=(Op.link a b).chunk
variable {α:Type} {s:α→Word}
theorem split_chunk {a:α→ℕ} (f:Numbers.N s a):Computes s (fun x=>splitChunk (a x)):=
  (((constant s [false]).computes.both f).both (constant s []).computes)
theorem link_chunk {a b:α→ℕ} (f:Numbers.N s a) (g:Numbers.N s b):Computes s (fun x=>linkChunk (a x) (b x)):=
  (((constant s [true]).computes.both (f.both g)).both (constant s []).computes)

theorem k_file:Numbers.N raw k:=(copy raw).computes.second.second.second.first
theorem split_words:Computes raw (fun p=>erase p.splitOps):=by
  let s:=key raw (n:=k)
  have src:=SumDispatch.source raw k
  have graph_:Computes s (PhysicalGraph.raw∘G∘Sigma.fst):=src.first
  have ids:Computes s (fun z:Item k=>PhysicalBank.raw z.1.tracks):=src.second.second.second.second
  have index_:=PhysicalBank.read (fun z:Item k=>z.1.tracks) ids (PhysicalGraph.sizeM graph_) Sigma.snd (ordinal raw k)
  have body:=split_chunk index_
  apply (FiniteBatch.original (fun (p:Batch) i=>splitChunk (p.tracks i).val) k_file body).congr
  intro p;rw [flat,splitOps,List.map_ofFn];rfl

theorem link_words:Computes raw (fun p=>erase p.linkOps):=by
  let n:=fun p:Batch=>p.k+1
  let s:=key raw (n:=n)
  have src:=SumDispatch.source raw n
  have host:Computes s (PhysicalGraph.raw∘G∘Sigma.fst):=src.first
  have size_:=PhysicalGraph.sizeM host
  have cap:Numbers.N s (fun z:Item n=>z.1.k):=src.then_ (k_file.reindex Sigma.fst)
  have a_:Numbers.N s (fun z:Item n=>z.1.a.val):=src.second.first
  have b_:Numbers.N s (fun z:Item n=>z.1.b.val):=src.second.second.first
  have ix:=ordinal raw n
  have prev:=plus (plus size_ (mul (const s 4) (minus ix (const s 1)))) (const s 2)
  have up:=plus (plus size_ (mul (const s 4) ix)) (const s 1)
  have first_:Numbers.N s (fun z:Item n=>z.1.first z.2):=by
    apply (chooseN (equals ix (const s 0)) a_ prev).congr;intro z;simp only [first,decide_eq_true_eq,Function.comp_apply]
  have last__:Numbers.N s (fun z:Item n=>z.1.last_ z.2):=by
    apply (chooseN (equals ix cap) b_ up).congr;intro z;simp only [last_,decide_eq_true_eq,Function.comp_apply]
  have body:=link_chunk first_ last__
  apply (FiniteBatch.original (fun (p:Batch) i=>linkChunk (p.first i) (p.last_ i)) (plus k_file (const raw 1)) body).congr
  intro p;rw [flat,linkOps,List.map_ofFn];rfl

theorem instructions:Computes raw (fun p=>erase p.ops):=by
  apply (split_words.append link_words).congr
  intro p;rw [ops,flat,flat,flat,List.map_append,List.flatten_append]
theorem original:Computes raw (fun p=>p.source.result.raw):=by
  have job:Computes raw (Source.raw∘Batch.source):=(copy raw).computes.first.both instructions
  exact job.then_ (Source.original.reindex Batch.source)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Batch
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Batch.original
