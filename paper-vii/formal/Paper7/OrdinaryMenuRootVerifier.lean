import Paper7.OrdinaryMenuCounting
import Paper7.GlobalLayoutFixedLegal
/-! At an original first level all vertices are original directory records.
Their stored tables and all actual matrix rows are read on ordinary machines
inside one port-assignment witness. The threshold guess is the only count. -/
noncomputable section
namespace Paper7.OrdinaryMenuVerifier
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeValueOracle CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open GlobalLayout
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {α:Type} (read:α→Read) (atRoot:∀i,(read i).site=.original)

include atRoot in
theorem ordinary_entry (roots:Archived.OriginalComputes read):Prints (fun i=>(read i).q.source) (fun i=>(read i).display):=by
  let idx:=fun i:α=>(⟨i,atRoot i⟩:Archived.Root read)
  let ref:=fun i:α=>(read i).rootLookup (atRoot i)
  let entry:=fun i:α=>Archived.rootJob read (idx i)
  have find_:Prints (fun i=>(read i).q.word) (fun i=>(entry i).metadata.file false):=by
    apply Capped.totalize
    apply ((LocalCall.lookup.computes.reindex ref).source_congr (fun i=>address_file ..)).congr
    intro _;rfl
  have native:Prints (fun i=>(read i).q.word) (fun i=>(read i).display):=by
    apply (find_.then_ (Capped.totalize ((Archived.original_file read roots).reindex idx))).congr
    intro i;exact (read i).root_value (atRoot i)
  exact (OwnerFile.request.reindex (fun i=>(read i).q)).then_ native

variable (ask:α→ModeSample.At)
abbrev Draw:=ProbeDirect.draw ask
abbrev ReadAt:=ProbeOwners.read_ (Draw ask)
theorem factor_rows (all_:∀i,(ReadAt ask i).site=.original) (roots:Archived.OriginalComputes (ReadAt ask)):
    Prints (ProbeOwners.raw (Draw ask)) (fun a=>(ProbeOwners.bank (Draw ask) a).answer):=by
  let v:=Draw ask
  let p:=copy (ProbeOwners.request v)
  let q:=fun i:ProbeOwners.Vertex v=>(v i.1).1
  have graph:=p.first.first.then_ ((ProbeRaised.source.then_ (Rooted.geometry.reindex (fun z=>(ProbeRaised.atPoint z).r))).reindex q)
  have get:=((graph.both (ProbeOwners.printMask v)).both p.second).then_ (ordinary_entry (ReadAt ask) all_ roots)
  have data_:Prints (ProbeOwners.raw v) (fun a=>(ProbeOwners.bank v a).data):=
    ChoiceGrid.collect _ _ _ (ProbeOwners.count_ v) get
  exact ((ProbeOwners.shape v).both data_).then_ (Capped.totalize (Factors.product_file.reindex (ProbeOwners.bank v)))

theorem witness (all_:∀i,(ReadAt ask i).site=.original) (roots:Archived.OriginalComputes (ReadAt ask)):
    Prints (WeightedPaths.file (ProbeDirect.domain ask)) (WeightedPaths.output (ProbeDirect.domain ask)):=by
  let v:=Draw ask;let s:=WeightedPaths.file (ProbeDirect.domain ask)
  let old:=ProbeOwners.bank v
  let b:=fun a=>ProbeDirect.bank (v a)
  let pair_:=fun u=>pair (head (b u).s (b u).w (b u).ell) (pair (old u).answer (b u).answer)
  have val:Prints s pair_:=(ProbeDirect.head_file.reindex v).both
    ((factor_rows ask all_ roots).both (ProbeDirect.row_product.reindex v))
  let T:=fun u=>Element (b u).s (b u).w (b u).ell
  let l:(u:WeightedPaths.Choice (ProbeDirect.domain ask))→T u:=fun u=>∏j,(old u).factor j
  let r:(u:WeightedPaths.Choice (ProbeDirect.domain ask))→T u:=fun u=>∏j,(b u).factor j
  have op:=computed true (fun u=>(b u).s) (fun u=>(b u).w) (fun u=>(b u).ell) l r
    (a:=pair_) (copy pair_).first (copy pair_).second.first (copy pair_).second.second
  apply (val.then_ op).congr;intro u
  let q:=(v u).1;let π:=q.level.φ q.t
  apply congrArg (block _ _ _)
  change l u*r u=π (ProbeDirect.vertices (v u)*∏e,ProbeDirect.affine (v u) e)
  rw [map_mul,map_prod];exact congrArg (·*r u) (ProbeOwners.actual v u)

theorem one (all_:∀i,(ReadAt ask i).site=.original) (depth:ProbeOwners.Vertex (Draw ask)→ℕ)
    (tables:∀i,(ReadAt ask i).h.g.descriptor=Threshold.store (ReadAt ask i).h (depth i))
    (fits:∀i,(ReadAt ask i).bs.length≤depth i):
    ∃F:Input→ℕ,SharpP F ∧ ∀q:WeightedPaths.Cell (ProbeDirect.domain ask),∀j:Fin ((ask q.a).level.w (ask q.a).t),
      (F (Fields.word (WeightedPaths.Cell.source _ q))).testBit j.val=
        (WeightedPaths.coord (ProbeDirect.domain ask) q (((ask q.a).level.q (ask q.a).t).sample
          ((ask q.a).level.values (ask q.a).t) (ask q.a).j.val)).val.testBit j.val:=by
  have roots:=Threshold.source_tables (ReadAt ask) depth tables (fun i _=>fits i)
  obtain ⟨F,sharp,digit⟩:=WeightedPaths.selected_bit _ (ProbeDirect.dimensions ask) (witness ask all_ roots)
  exact ⟨F,sharp,fun q j=>by rw [←ProbeDirect.result ask q.a];exact digit q j⟩
end Paper7.OrdinaryMenuVerifier
#print axioms Paper7.OrdinaryMenuVerifier.witness
#print axioms Paper7.OrdinaryMenuVerifier.one
