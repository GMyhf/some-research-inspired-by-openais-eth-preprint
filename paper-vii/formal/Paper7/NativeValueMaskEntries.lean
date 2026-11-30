import Paper7.NativeValueHistoryEntries
import Paper7.NativeValueFactorProduct
import Paper7.FinitePrecisionOraclePrefix
import Paper7.NativeDfsGeneratedLeaf

/-! Choosing the edge bits produces a complete bank of actual inherited
vertex factors. Its one batch contains precisely the physical queries
of the original owner trace, including any empty vertex classes. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators

theorem OneRound.left_data {α:Type} {src head tail_:α→Files.Word} (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (left:Prints src head) (right:OneRound (CountBits.oracle O) src tail_):
    OneRound (CountBits.oracle O) src (fun a=>pair (head a) (tail_ a)):=by
  have pref:=OneRound.ordinary O std (left.both (constant src [])).computes
  apply (pref.append right).congr;intro a
  simp only [Files.pair,Counter.Tagged.pairWord,List.append_assoc,List.nil_append]

namespace Mask
variable {α:Type} (node:α→Leaf)
abbrev Item:Type:=Σa,(node a).assignment
abbrev N (a:Item node):ℕ:=(node a.1).n.graph.V+(node a.1).n.graph.H
abbrev Vertex:Type:=Σa:Item node,Fin (N node a)
def read_ (v:Vertex node):Read:=(node v.1.1).read v.1.2 v.2
def leafFile (a:Item node):Files.Word:=(node a.1).r.leaf.source
def source (a:Item node):Files.Word:=pair (leafFile node a) (List.ofFn a.2)
def bank (a:Item node):Factors.Bank:=
  let z:=node a.1
  ⟨z.n.scale,z.n.p,z.n.ell,N node a,fun j=>(z.φ ((z.read a.2 j).tensor))⟩

def graph (a:Item node):= (node a.1).r.geom

theorem all_factors (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (read_ node)):
    OneRound (CountBits.oracle O) (source node) (fun a=>(bank node a).data):=by
  have count_:Prints (source node) (fun a=>tally (N node a)):=(copy (source node)).first.second.second.second.second.first
  apply OneRound.many (source node) (N node) (fun a j=>(bank node a).row j) count_
  let input:=fun z:Vertex node=>pair (source node z.1) (tally z.2.val)
  have parts:=copy input
  have base:Prints input (fun z=>(read_ node z).q.source):=(parts.first.first.first.both parts.first.second).both parts.second
  exact OneRound.before base.computes (Archived.owner (read_ node) O std roots)

theorem shape:Prints (source node) (fun a=>(bank node a).shape.source):=by
  let p:=copy (source node);let ctx:=p.first.second
  exact (constant (source node) []).both (ctx.first.both (ctx.second.first.both (ctx.second.second.first.both
    (ctx.second.second.second.first.both (constant (source node) [])))))

theorem staged (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (read_ node)):
    OneRound (CountBits.oracle O) (source node) (fun a=>(bank node a).staged):=
  OneRound.left_data O std (shape node) (all_factors node O std roots)

theorem total (a:Item node):(∏j,(bank node a).factor j)=
    (node a.1).φ (NativeCount.assignmentWeight (node a.1).network a.2):=by
  let z:=node a.1;let σ:=a.2
  let l:=fun j:Fin z.n.graph.V=>z.entry (Fin.castAdd z.n.graph.H j)
  let r:=fun j:Fin z.n.graph.H=>z.entry (Fin.natAdd z.n.graph.V j)
  have term (i:z.vertex):rowEntry z.n.graph.x z.n.graph.y l r σ i=(z.read σ i).tensor:=
    OwnerFile.combined_port z.r.geom z.entry σ i
  change (∏i,z.φ ((z.read σ i).tensor))=_
  rw [←map_prod,←funext term,mask_product]
  rfl

end Mask
end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.Mask.staged
#print axioms Paper7.NativeValueOracle.Mask.total
