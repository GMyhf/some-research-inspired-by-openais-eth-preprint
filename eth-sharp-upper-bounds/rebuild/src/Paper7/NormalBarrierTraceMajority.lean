import Paper7.NormalBarrierTraceCounts
import Paper7.NormalBarrierStreamScan

/-! From the untouched predicate, scan a full absolute-trace slice
with one counter, stream these counts through majority cancellation,
and rescale the chosen count to the original Boolean cube. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier Finset
open scoped Classical BigOperators
variable (K:Type) [Field K] [Fintype K] [Algebra F K] {w r:ℕ}
variable (order:Fin (Fintype.card K)≃K)

def read (C:X w→Bool) (b:K) : ℕ := Stream.run order (fun a=>C (probe K b a)) Stream.bump 0
def voted (C:X w→Bool) : ℕ := (Stream.run order (read K order C) Stream.next (0,0)).1
def result (C:X w→Bool) : ℕ := voted K order C*2^w/Fintype.card K

theorem read_eq (C:X w→Bool) (b:K) : read K order C b=sliceCount K C b := Stream.run_bits .. 

omit [Algebra F K] in
theorem majority_rule (h:K→ℕ) (forbidden:Finset K) (small:2*forbidden.card<Fintype.card K)
    (k:ℕ) (constant:∀b,b∉forbidden→h b=k) :
    (Stream.run order h Stream.next (0,0)).1=k := by
  rw [Stream.run_eq]
  apply Stream.true_majority
  rw [List.length_ofFn,Stream.hits]
  have sub:forbiddenᶜ⊆univ.filter (fun b=>h b=k):=fun i hi=>mem_filter.mpr ⟨mem_univ _,constant _ (mem_compl.mp hi)⟩
  have size:=card_le_card sub
  rw [card_compl] at size
  omega

theorem exact_count (C:X w→Bool) (L:X w→ₗ[F]X r) (onto:Function.Surjective L) (g:X r→Bool)
    (factors:C=g ∘ L) (hw:0<w) (field:2*((2^r-1)*(w-1))<Fintype.card K) :
    result K order C=accepted C := by
  have small:2*(bad K L).card<Fintype.card K:=lt_of_le_of_lt (Nat.mul_le_mul_left 2 (bad_bound K L onto hw)) field
  obtain ⟨b₀,_,good⟩:=exists_mem_notMem_of_card_lt_card (t:=univ) (s:=bad K L) (by rw [card_univ];omega)
  have correct:=good_ratio K C L onto g factors b₀ good
  have chosen : voted K order C=sliceCount K C b₀ := by
    apply majority_rule K order _ (bad K L) small
    intro b ok
    rw [read_eq]
    exact Nat.eq_of_mul_eq_mul_right (show 0<2^w by positivity) ((good_ratio K C L onto g factors b ok).trans correct.symm)
  rw [result,chosen,correct,Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem flat_detection (C:X w→Bool) (hw:0<w) (field:((2^r-1)*(w-1))<Fintype.card K)
    (promise:(∃x,C x=true)→∃(L:X w→ₗ[F]X r),Function.Surjective L ∧ ∃y,∀x,L x=y→C x=true) :
    (∃b a:K,C (probe K b a)=true) ↔ ∃x,C x=true := by
  constructor
  · rintro ⟨b,a,ha⟩;exact ⟨_,ha⟩
  · intro yes;obtain ⟨L,onto,y,inside⟩:=promise yes
    obtain ⟨b,_,good⟩:=exists_mem_notMem_of_card_lt_card (t:=univ) (s:=bad K L) (by rw [card_univ];exact (bad_bound K L onto hw).trans_lt field)
    exact ⟨b,membership K L y b good inside⟩

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.exact_count
#print axioms Paper7.NormalBarrier.TraceSlices.flat_detection
