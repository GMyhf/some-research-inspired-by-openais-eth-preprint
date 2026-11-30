import T2ModeMachineGrouping
import NativeModeFoundation
import Paper7.NativeDfsLeafMaskFile

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open NativeDfsLeaf.MaskFile (mask)
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure ScheduleSeed where
  a : BranchInput
  K : Nat
  J : Nat

def ScheduleSeed.src (s : ScheduleSeed) := pair (tally s.K) (pair (tally s.J) s.a.file)
def ScheduleSeed.p (s : ScheduleSeed) := s.a.n+1
def ScheduleSeed.bits (s : ScheduleSeed) := Nat.clog 2 (s.K+1)*(s.J*s.J)

/-- The counters' physical start uses only the measured width, not
a length field of value 2^width. -/
theorem measured_counter_extent :
    Computes ScheduleSeed.src (fun s=>tally s.bits) := by
  let p := copy ScheduleSeed.src
  have width : Computes ScheduleSeed.src (fun s=>tally (Nat.clog 2 (s.K+1))) := by
    apply (p.first.computes.then_ (NativeBucket.Width.reads_dimension.reindex ScheduleSeed.K)).congr
    intro s
    exact congrArg tally ((NativeBucket.Width.clog_size s.K).symm)
  let prep := fun s : ScheduleSeed=>pair (tally (Nat.clog 2 (s.K+1))) (tally s.J)
  have b : Computes ScheduleSeed.src prep := width.both p.second.first.computes
  let t := copy prep
  let v := fun s : ScheduleSeed=>![Nat.clog 2 (s.K+1),s.J]
  have r (i : Fin 2) : Prints prep (fun s=>tally (v s i)) := by
    fin_cases i
    · exact t.first
    · exact t.second
  let term_ := ((Term.var 0 : Term 2).times ((Term.var 1).times (.var 1)))
  have q := term prep (by decide:2≤252) v r term_
  apply (b.then_ q.computes).congr
  intro s
  simp [term_,Term.times_value,Term.eval,v,ScheduleSeed.bits]

theorem zero_mask (p : Nat) : mask p 0 = List.replicate p false := by
  unfold mask
  rw [NativeBinary.low_digits]
  simp [Nat.zero_testBit,List.ofFn_eq_map,List.map_const']

theorem zero_encoded (p : Nat) : encode p (0:Coeff p) = List.replicate p false := by
  rw [encode,ZMod.val_zero]
  exact zero_mask p

theorem actual_zero_word : Prints tally (fun p=>List.replicate p false) := by
  apply (substitute tally (fun _=>[false])).congr
  intro p
  simp [tally,←List.map_eq_flatMap]

def ScheduleSeed.initial (s : ScheduleSeed) :=
  pair (pair (tally s.p) s.src) (pair (mask s.bits 0) (encode s.p 0))

theorem actual_scheduler_seed : Computes ScheduleSeed.src ScheduleSeed.initial := by
  let p := copy ScheduleSeed.src
  let prec := p.second.second.first.successor
  have word := measured_counter_extent.then_ (actual_zero_word.reindex ScheduleSeed.bits).computes
  have zero := prec.then_ (actual_zero_word.reindex ScheduleSeed.p)
  apply ((prec.both p).computes.both (word.both zero.computes)).congr
  intro s
  simp only [ScheduleSeed.initial,zero_mask,zero_encoded,Function.comp_apply,ScheduleSeed.p]

#print axioms measured_counter_extent
#print axioms actual_scheduler_seed
end SharpETH.Compact.ModeTraversal

namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open SharpETH.Compact.T2ModeMachine (groups computes_groups)

def branchMeasuredSeed (k : Nat) (a : BranchInput) : ScheduleSeed :=
  ⟨a,a.K k,groups a.n⟩

/-- Initialize the complete measured mode-counter state from the actual
retained branch frame. K, J, p, counter width, and the zero residue
are all produced on the actual machine; the query is retained verbatim. -/
theorem actual_branch_seed (k : Nat) :
    Computes BranchInput.file (ScheduleSeed.initial ∘ branchMeasuredSeed k) := by
  let s := copy BranchInput.file
  have j := s.first.computes.then_ (computes_groups.reindex BranchInput.n)
  have h : Computes BranchInput.file (ScheduleSeed.src ∘ branchMeasuredSeed k) :=
    (measured_K k).both (j.both s.computes)
  exact h.then_ (actual_scheduler_seed.reindex (branchMeasuredSeed k))

#print axioms actual_branch_seed
end SharpETH.Compact.ModeTraversal

