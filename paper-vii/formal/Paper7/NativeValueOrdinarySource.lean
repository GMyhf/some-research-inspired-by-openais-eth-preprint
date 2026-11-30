import Paper7.NativeValueOrdinaryCounting
import Paper7.NativeValueGroupProduct
import Paper7.NativeValueLeafCursor

/-! Under the stated ordinary #P-in-FP hypothesis, both actual count
layers for a descendant are eliminated. Every tape in the result is
ordinary and its time polynomial is measured on the given root frame. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
set_option maxHeartbeats 1700000

theorem ordinary_packet (all_:CountsInFP):Prints Named.file (fun a=>a.job.result):=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  exact (named_questions O std).simulated (RawCount.bits (all_ O sharp))

namespace Contraction
variable {α:Type} (node:α→Leaf)
theorem ordinary_count (all_:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ node)):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧ ∀q:Address node,
      (F (Fields.word q.file):FinitePrecision.Word q.w)=Address.coordinate node q q.leaf.result:=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  obtain ⟨F,member,ok⟩:=Padding.without_oracle (RawCount.bits (all_ O sharp))
    (Address.file node) (Address.N node) (witness_size node) (fun w:Witness node=>(test node w).source)
    (fun w:Witness node=>(test node w).array.verdict) (questions node O std roots) (Weight.after_product.reindex (test node))
  exact ⟨F,member,fun q=>by rw [ok,actual_count node q]⟩

theorem ordinary_original (all_:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ node)):
    Prints (fun a=>(node a).r.source) (fun a=>(node a).file):=by
  obtain ⟨F,member,ok⟩:=ordinary_count node all_ roots
  exact (complete_plan node F (coordinate_plan node F ok)).simulated (RawCount.bits (all_ F member))
end Contraction

namespace GroupProduct
theorem ordinary_original {α:Type} (job:α→Job) (all_:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ (child job))):
    Prints (raw job) (fun a=>(job a).answer):=by
  have entries:Prints (request job) (fun i=>(child job i).file):=(child_source job).then_
    (Contraction.ordinary_original (child job) all_ roots)
  let f:=fun (a:α) (j:ℕ)=>if h:j<(job a).limit.val then (job a).bank.row ⟨j,h⟩ else []
  have items:Computes (request job) (fun z=>f z.1 z.2.val):=entries.computes.congr (fun z=>by simp only [f,dif_pos z.2.isLt];rfl)
  have words:=collected (raw job) (fun a=>(job a).limit.val) f (copy (raw job)).second items
  have bank:Computes (raw job) (fun a=>(job a).bank.data):=by
    apply words.congr;intro a;change (List.range (job a).limit.val).flatMap (f a)=_
    rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro i _;simp only [f,dif_pos i.isLt];rfl
  have op:Computes (raw job) (fun a=>(job a).bank.answer):=
    ((shape.reindex job).computes.both bank).then_ (Factors.product_file.reindex (fun a=>(job a).bank))
  exact Capped.totalize (op.congr (fun a=>(job a).finished))
end GroupProduct
end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.Contraction.ordinary_original
#print axioms Paper7.NativeValueOracle.GroupProduct.ordinary_original
