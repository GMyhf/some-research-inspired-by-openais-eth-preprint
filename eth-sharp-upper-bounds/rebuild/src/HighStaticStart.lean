import HighRankMachineFrame
import NativePortFilter

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Compact
set_option warningAsError true
set_option autoImplicit false

private theorem zero_bits (n : ℕ) : lowBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lowBits,ih,List.replicate_succ]

theorem start_file : Prints Query.static (fun q=>q.state 0) := by
  let p := copy Query.static
  let flags0 := fun q : Query => List.ofFn (flags q)
  have blank : Prints Query.static (fun q=>List.replicate q.n false) := by
    apply (p.first.then_ (substitute flags0 (fun _=>[false]))).congr
    intro q
    rw [←List.map_eq_flatMap]
    simp [flags0]
  have low : Prints Query.static (fun q=>packRank q 0) := by
    let call := fun q : Query=>NativePortFilter.Job.mk q.n (flags q) (fun _=>false)
    have source : Prints Query.static (fun q=> (call q).source) := by
      apply (p.first.both blank).congr
      intro q
      simp [call,NativePortFilter.Job.source]
    apply (source.then_ (NativePortFilter.prints.reindex call)).congr
    intro q
    simp [call,NativePortFilter.Job.out,packRank,Paper7.NativeDfsLeaf.MaskFile.mask,Paper7.NativeBinary.low_digits]
  have acc : Prints Query.static (fun q=>lowBits (q.n+1) (rankCount q 0)) := by
    apply (blank.append (constant Query.static [false])).congr
    intro q
    rw [rankCount_zero,zero_bits,List.replicate_succ']
  exact p.both (low.both acc)

#print axioms start_file
end SharpETH.HighLaunch
