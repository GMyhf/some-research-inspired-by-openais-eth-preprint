import Paper7.QuantumTrialPrefix
import Paper7.NativeMomentSource
import Paper7.NativeBinaryPrefixMemory

/-! Two original signed probability pairs are followed immediately by
the actual chronological fair bits. Leading zeroes of the latter
are measured and retained; a zero-length prefix has ordinal zero. -/
namespace Paper7.QuantumTrialSource
open QuantumTrialProgram QuantumSurd QuantumComparison QuantumDyadic NativeBinary FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages.Preparation
def entry (p a:Pair):ℕ→ℤ | 0=>p.a | 1=>p.b | 2=>a.a | _=>a.b
def width_ (h t:ℕ):=magnitude (exponent h t)+1
def coefficientWords (H T:ℕ) (p a:Pair):List Bool:=let w:=width_ H T
  NativeMoment.blocks 4 (fun j=>encode w (entry p a j:Word w))
def original (H:ℕ) (p a:Pair) (bs:List Bool):=coefficientWords H bs.length p a++bs
theorem length_words (H T:ℕ) (p a:Pair):(coefficientWords H T p a).length=4*width_ H T:=by
  exact NativeMoment.blocks_length _ _ _ (fun _=>encode_length _)
theorem padded (bs:List Bool):
    bs=(BitStream.low bs.length (extendIndex 0 bs) []).reverse ∧ extendIndex 0 bs<2^bs.length:=by
  induction bs using List.reverseRecOn with
  | nil=>decide
  | append_singleton bs b ih=>
    rw [ordinal,List.length_append,List.length_singleton,BitStream.low,List.reverse_cons]
    cases b
    · change bs++[false]=(BitStream.low bs.length ((2*extendIndex 0 bs+0)/2) []).reverse++[_] ∧ _
      rw [show (2*extendIndex 0 bs+0)/2=extendIndex 0 bs by omega,←ih.1]
      constructor
      · congr 1;simp
      · rw [pow_succ];change 2*extendIndex 0 bs+0 < 2^bs.length*2;omega
    · change bs++[true]=(BitStream.low bs.length ((2*extendIndex 0 bs+1)/2) []).reverse++[_] ∧ _
      rw [show (2*extendIndex 0 bs+1)/2=extendIndex 0 bs by omega,←ih.1]
      constructor
      · congr 1;simp
      · rw [pow_succ];change 2*extendIndex 0 bs+1 < 2^bs.length*2;omega
theorem read_ (H:ℕ) (p a:Pair) (bs:List Bool):
    let w:=width_ H bs.length;let raw:=memory (original H p a bs)
    (∀j<4,view raw (w*j) w=encode w (entry p a j:Word w)) ∧
      ResidueSlices.number raw (4*w) bs.length=extendIndex 0 bs:=by
  let w:=width_ H bs.length;let ds:=coefficientWords H bs.length p a
  let raw:=memory (original H p a bs)
  have length_:ds.length=4*w:=length_words H bs.length p a
  obtain ⟨front,coins⟩:=view_split raw 0 ds bs (memory_view _)
  refine ⟨fun j hj=>?_,?_⟩
  · simpa only [Nat.zero_add] using NativeMoment.blocks_field w 4 0 j (fun u=>encode w (entry p a u:Word w)) (fun _=>encode_length _) raw hj front
  · rw [Nat.zero_add,length_] at coins
    exact NativeBinaryFieldNumber.exact raw _ _ _ (padded bs).2 (coins.trans (padded bs).1)
#print axioms read_
end Paper7.QuantumTrialSource
