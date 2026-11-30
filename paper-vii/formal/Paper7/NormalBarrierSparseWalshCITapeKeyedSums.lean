import Paper7.NormalBarrierSparseWalshCITapeMomentValues

/-! The physical signed reducer also returns a typed dictionary for
any injectively encoded fixed-width key. Its order is precisely the
order of the sorted tape, and its mathematical values are the sums
of the original input transactions. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.KeyedSums
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Code (I:Type) where
  bytes:I→Word
  width:ℕ
  size:∀i,(bytes i).length=width
  unique:Function.Injective bytes

variable {I:Type} (c:Code I)
def entry (x:I×ℤ):SignedGroup.Entry:=(c.bytes x.1,x.2)
def entries (xs:List (I×ℤ)):=xs.map (entry c)
def merged (xs:List (I×ℤ)):=SignedGroup.sums none (SignedGroup.arranged (entries c xs) c.width)
theorem exact_ (xs:List (I×ℤ)):
    ((merged c xs).map Prod.fst).Nodup ∧ (∀k,k∈(merged c xs).map Prod.fst↔k∈(entries c xs).map Prod.fst) ∧
    ∀k,SignedGroup.mass k (merged c xs)=SignedGroup.mass k (entries c xs) := by
  apply SignedGroup.exact_buckets
  intro r h;obtain ⟨q,_,rfl⟩:=List.mem_map.mp h;exact c.size q.1
def member (xs:List (I×ℤ)):= {r:SignedGroup.Entry//r∈merged c xs}
theorem recover {xs:List (I×ℤ)} (r:member c xs):∃i:I,c.bytes i=r.val.1 := by
  obtain ⟨q,h,at_⟩:=List.mem_map.mp (((exact_ c xs).2.1 _).mp (List.mem_map_of_mem r.property))
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp h;exact ⟨a.1,at_⟩
def index {xs:List (I×ℤ)} (r:member c xs):I:=Classical.choose (recover c r)
theorem located {xs:List (I×ℤ)} (r:member c xs):c.bytes (index c r)=r.val.1:=Classical.choose_spec (recover c r)
def keys (xs:List (I×ℤ)):List I:=(merged c xs).attach.map (@index _ c xs)
theorem encoded (xs:List (I×ℤ)):(keys c xs).map c.bytes=(merged c xs).map Prod.fst := by
  rw [keys,List.map_map]
  trans (merged c xs).attach.map (fun i=>i.val.1)
  · apply List.map_congr_left;intro r _;exact located c r
  · exact List.attach_map_val (l:=merged c xs) (f:=Prod.fst)
theorem unique (xs:List (I×ℤ)):(keys c xs).Nodup:=by
  have h:((keys c xs).map c.bytes).Nodup:=by rw [encoded];exact (exact_ c xs).1
  exact h.of_map _
theorem occurs (xs:List (I×ℤ)) (i:I):i∈keys c xs↔i∈xs.map Prod.fst := by
  have equivalence:c.bytes i∈(keys c xs).map c.bytes↔c.bytes i∈(entries c xs).map Prod.fst:=by rw [encoded];exact (exact_ c xs).2.1 _
  rw [List.mem_map_of_injective c.unique] at equivalence
  rw [entries,List.map_map] at equivalence
  change i∈keys c xs↔c.bytes i∈xs.map (c.bytes∘Prod.fst) at equivalence
  rw [←List.map_map,List.mem_map_of_injective c.unique] at equivalence;exact equivalence

def sum_ [DecidableEq I] (i:I) (xs:List (I×ℤ)):ℤ:=(xs.map (fun x=>if x.1=i then x.2 else 0)).sum
theorem amount [DecidableEq I] (xs:List (I×ℤ)) (i:I):SignedGroup.mass (c.bytes i) (entries c xs)=sum_ i xs := by
  simp only [SignedGroup.mass,entries,List.map_map,sum_]
  apply congrArg List.sum;apply List.map_congr_left;intro a _
  simp only [Function.comp_apply,SignedGroup.value,entry,c.unique.eq_iff]
theorem row_sum [DecidableEq I] {xs:List (I×ℤ)} (r:member c xs):r.val.2=sum_ (index c r) xs := by
  have h:=MomentRows.member_mass _ (exact_ c xs).1 _ r.property
  rw [←located c r,(exact_ c xs).2.2,amount] at h;exact h.symm
theorem output [DecidableEq I] (w:ℕ) (xs:List (I×ℤ)):
    SignedGroup.result w c.width (entries c xs)=
    Scratch.Map.records ((keys c xs).map (fun i=>Files.pair (c.bytes i) (SignedGroup.word w (sum_ i xs)))) := by
  unfold SignedGroup.result;apply congrArg Scratch.Map.records
  simp only [keys,List.map_map]
  trans (merged c xs).attach.map (fun i=>TapeGroup.bytes (SignedGroup.wire w i.val))
  · exact (List.attach_map_val (l:=merged c xs) (f:=fun r=>TapeGroup.bytes (SignedGroup.wire w r))).symm
  · apply List.map_congr_left;intro r _
    change Files.pair r.val.1 (SignedGroup.word w r.val.2)=_
    rw [←located c r,row_sum c r];rfl

end Paper7.NormalBarrier.SparseWalshCI.KeyedSums
#print axioms Paper7.NormalBarrier.SparseWalshCI.KeyedSums.output

