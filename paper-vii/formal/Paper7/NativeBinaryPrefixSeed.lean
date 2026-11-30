import Paper7.NativeBinaryMemory
import Paper7.WordMultiTapeExecution

/-! Every variable input bit has one literal occurrence in the actual
initial data tape. Public program bytes are fixed constants. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape

def prefixSeed (pre : List Bool) (n j : ℕ) : Seed n:=
  if h:j<pre.length then .inr pre[j] else
    if h:j-pre.length<n then .inl ⟨j-pre.length,h⟩ else .inr false

theorem prefix_seed_value (pre : List Bool) (n j : ℕ) (x : Fin n→Bool) :
    seedValue x (prefixSeed pre n j)=memory (pre++List.ofFn x) j := by
  have nonnegative : ¬(j:ℤ)<0:=by omega
  simp only [memory,WordSimulation.MultiTape.Streaming.sym,if_neg nonnegative,Int.toNat_natCast]
  by_cases head : j<pre.length
  · rw [List.getElem?_append_left head,List.getElem?_eq_getElem head]
    simp only [prefixSeed,dif_pos head,seedValue,Sum.elim_inr,id_eq,Option.getD_some]
  · rw [List.getElem?_append_right (by omega)]
    by_cases tail_ : j-pre.length<n
    · rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn];exact tail_)]
      simp only [prefixSeed,dif_neg head,dif_pos tail_,seedValue,Sum.elim_inl,Option.getD_some,List.getElem_ofFn]
    · rw [List.getElem?_eq_none (by simp only [List.length_ofFn];omega)]
      simp only [prefixSeed,dif_neg head,dif_neg tail_,seedValue,Sum.elim_inr,id_eq,Option.getD_none]

#print axioms prefix_seed_value
end Paper7.NativeBinary
