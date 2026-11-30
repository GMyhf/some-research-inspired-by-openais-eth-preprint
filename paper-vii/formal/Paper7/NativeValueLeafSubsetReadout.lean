import Paper7.NativeValueOrdinarySource

/-! A named leaf accumulator returns the full original mixed-ring block.
The bounded witness machine reads and tests the supplied membership
predicate on the actual edge assignment. The same construction handles
the full and empty prefixes. -/
noncomputable section
namespace Paper7.NativeValueOracle.LeafSubset
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
attribute [local irreducible] OneRound Computes Prints PermissionModulusLift.lifted
set_option maxHeartbeats 1250000
variable {α:Type} (node:α→Leaf) (ctx:α→Files.Word) (keep:(a:α)→(node a).assignment→Bool)
def source (a:α):Files.Word:=pair (ctx a) (node a).r.source
def result (a:α):Files.Word:=block (node a).n.scale (node a).n.p (node a).n.ell ((node a).φ (sum_ node keep a))
def cell (q:Q node):Files.Word:=NativeBinary.encode q.w
    (Contraction.Address.coordinate node q (q.leaf.φ (sum_ node keep q.index_)))

theorem counted (hyp:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ node))
    (admitted:Prints (membership node ctx) (fun p=>[tag node keep p])):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧ ∀q:Q node,(F (Fields.word (file node ctx q)):FinitePrecision.Word q.w)=
      Contraction.Address.coordinate node q (q.leaf.φ (sum_ node keep q.index_)):=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  let s:=file node ctx;let r:=raw node ctx
  have issued:Prints r (Contraction.Witness.source node):=(copy r).first.second.both (copy r).second
  have actual:Prints r (fun p:W node=>[(Contraction.test node p).array.verdict]):=
    issued.then_ (((Contraction.questions node O std roots).simulated (RawCount.bits (hyp O sharp))).then_
      (Capped.totalize (Weight.after_product.reindex (Contraction.test node))))
  have test:=((membership_file node ctx).then_ admitted)
  have run_:Prints r (fun p:W node=>[tag node keep p && (Contraction.test node p).array.verdict]):=by
    apply (MaskFile.choose test actual (constant r [false])).congr
    intro p;cases tag node keep p <;>simp
  obtain ⟨F,member,counts⟩:=Padding.ordinary s (Contraction.Address.N node)
    ((copy s).second.then_ (Contraction.witness_size node)) _ run_
  exact ⟨F,member,fun q=>by rw [counts,answer node keep q]⟩

theorem cells (F:Input→ℕ) (counts:∀q:Q node,(F (Fields.word (file node ctx q)):FinitePrecision.Word q.w)=
      Contraction.Address.coordinate node q (q.leaf.φ (sum_ node keep q.index_))):
    OneRound (CountBits.oracle F) (file node ctx) (cell node keep):=by
  let s:=file node ctx
  have input:Prints s (fun q=>Fields.bits (Fields.word (s q))):=(copy s).congr (fun q=>(Fields.bits_word _).symm)
  have width_:Prints s (fun q=>tally q.w):=(copy s).second.then_ (Contraction.layout node).second.second.first
  exact (count_word s (fun q=>Fields.word (s q)) (Contraction.Address.w node) F input width_).congr
    (fun q=>congrArg (NativeBinary.encode q.w) (counts q))

theorem readout (F:Input→ℕ) (item:OneRound (CountBits.oracle F) (file node ctx) (cell node keep)):
    OneRound (CountBits.oracle F) (source node ctx) (result node keep):=by
  let s:=source node ctx
  let l:=fun a=>(node a).n.ell
  let d:=fun r:Contraction.Row node=>degree (node r.1).n.scale
  let rs:=fun r:Contraction.Row node=>pair (s r.1) (tally r.2.val)
  let cs:=fun c:Contraction.Col node=>pair (rs c.1) (tally c.2.val)
  have outer:Prints s (fun a=>tally (l a)):=(copy s).second.then_ ((Rooted.field 7).reindex (fun a=>(node a).r))
  have inner:Prints rs (fun r=>tally (d r)):=(copy rs).first.second.then_ (Rooted.extension.reindex (fun r:Contraction.Row node=>(node r.1).r))
  have idx:Prints cs (fun c=>file node ctx (Contraction.address node c)):=(copy cs).first.first.first.both
    ((copy cs).first.first.second.both ((copy cs).first.second.both (copy cs).second))
  let words:=fun (r:Contraction.Row node) (i:Fin (d r))=>cell node keep (Contraction.address node ⟨r,i⟩)
  have entry:OneRound (CountBits.oracle F) cs (fun c=>words c.1 c.2):=OneRound.before idx.computes (item.reindex (Contraction.address node))
  have rows:=OneRound.many rs d words inner entry
  apply (OneRound.many s l (fun a j=>(List.finRange (d ⟨a,j⟩)).flatMap (words ⟨a,j⟩)) outer rows).congr
  intro a
  let z:=node a;let e:=degree z.n.scale
  let arr:=PermissionJetRingRegisters.array _ (PermissionModulusLift.monic z.n.scale) (real_degree z.n.scale) (z.φ (sum_ node keep a))
  change _=PermissionCoordinateInput.xBlock z.n.p z.n.ell e arr
  rw [RootWord.flatten _ _ _ _ (by rw [show e=degree z.n.scale from rfl,dim];omega)]
  change (List.finRange z.n.ell).flatMap _=(List.range z.n.ell).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro r _
  change (List.finRange e).flatMap _=(List.range e).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];rfl

theorem full (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node))
    (admitted:Prints (membership node ctx) (fun p=>[tag node keep p])):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ OneRound (CountBits.oracle F) (source node ctx) (result node keep):=by
  obtain ⟨F,member,h⟩:=original node ctx keep O std roots admitted
  exact ⟨F,member,readout node ctx keep F (cells node ctx keep F h)⟩

theorem ordinary (hyp:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ node))
    (admitted:Prints (membership node ctx) (fun p=>[tag node keep p])):
    Prints (source node ctx) (result node keep):=by
  obtain ⟨F,member,h⟩:=counted node ctx keep hyp roots admitted
  exact (readout node ctx keep F (cells node ctx keep F h)).simulated (RawCount.bits (hyp F member))
end Paper7.NativeValueOracle.LeafSubset
#print axioms Paper7.NativeValueOracle.LeafSubset.full
#print axioms Paper7.NativeValueOracle.LeafSubset.ordinary
