import Paper7.NativeValueContractionCount
import Paper7.NativeValueCountReadout

/-! One fixed outer oracle works for the selected coordinate or the whole
original binary contraction block at any legal input depth. The ordinary
writer generates every outer-oracle address from the original frame. -/
noncomputable section
namespace Paper7.NativeValueOracle.Contraction
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
set_option maxHeartbeats 1500000
attribute [local irreducible] Prints Computes OneRound Relative
variable {α:Type} (node:α→Leaf)

def Address.word (q:Address node):Files.Word:=NativeBinary.encode q.w (Address.coordinate node q q.leaf.result)

theorem coordinate_plan (F:Input→ℕ) (correct:∀q:Address node,
    (F (Fields.word q.file):FinitePrecision.Word q.w)=Address.coordinate node q q.leaf.result):
    OneRound (CountBits.oracle F) (Address.file node) (Address.word node):=by
  let src:=Address.file node
  have input:Prints src (fun q=>Fields.bits (Fields.word (q.file))):=(copy src).congr (fun q=>(Fields.bits_word q.file).symm)
  have w:Prints src (fun q=>tally q.w):=(layout node).second.second.first
  exact (count_word src (fun q=>Fields.word q.file) (Address.w node) F input w).congr (fun q=>congrArg (NativeBinary.encode q.w) (correct q))

abbrev Row:=Σa,Fin (node a).n.ell
abbrev Col:=Σr:Row node,Fin (degree (node r.1).n.scale)
def address (u:Col node):Address node:=⟨u.1.1,u.1.2,u.2⟩

theorem complete_plan (F:Input→ℕ) (cell:OneRound (CountBits.oracle F) (Address.file node) (Address.word node)):
    OneRound (CountBits.oracle F) (fun a=>(node a).r.source) (fun a=>(node a).file):=by
  let s:=fun a=>(node a).r.source
  let l:=fun a=>(node a).n.ell
  let d:=fun r:Row node=>degree (node r.1).n.scale
  let rs:=fun r:Row node=>pair (s r.1) (tally r.2.val)
  let cs:=fun c:Col node=>pair (rs c.1) (tally c.2.val)
  have outer:Prints s (fun a=>tally (l a)):=(Rooted.field 7).reindex (fun a=>(node a).r)
  have inner:Prints rs (fun r=>tally (d r)):=(copy rs).first.then_ (Rooted.extension.reindex (fun r:Row node=>(node r.1).r))
  have idx:Prints cs (fun c=>(address node c).file):=(copy cs).first.first.both ((copy cs).first.second.both (copy cs).second)
  let words:=fun (r:Row node) (i:Fin (d r))=>(address node ⟨r,i⟩).word
  have entry:OneRound (CountBits.oracle F) cs (fun c=>words c.1 c.2):=OneRound.before idx.computes (cell.reindex (address node))
  have rows:=OneRound.many rs d words inner entry
  apply (OneRound.many s l (fun a j=>(List.finRange (d ⟨a,j⟩)).flatMap (words ⟨a,j⟩)) outer rows).congr
  intro a
  let z:=node a;let e:=degree z.n.scale
  let arr:=PermissionJetRingRegisters.array _ (PermissionModulusLift.monic z.n.scale) (real_degree z.n.scale) z.result
  change _=PermissionCoordinateInput.xBlock z.n.p z.n.ell e arr
  rw [RootWord.flatten _ _ _ _ (by rw [show e=degree z.n.scale from rfl,dim];omega)]
  change (List.finRange z.n.ell).flatMap _=(List.range z.n.ell).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro r _
  change (List.finRange e).flatMap _=(List.range e).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];rfl

theorem original_file (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      OneRound (CountBits.oracle F) (Address.file node) (Address.word node) ∧
      Relative (CountBits.oracle F) (fun a=>(node a).r.source) (fun a=>(node a).file):=by
  obtain ⟨F,member,ok⟩:=original node O std roots
  have one:=coordinate_plan node F ok
  exact ⟨F,member,one,(complete_plan node F one).runs⟩

end Paper7.NativeValueOracle.Contraction
#print axioms Paper7.NativeValueOracle.Contraction.original_file
