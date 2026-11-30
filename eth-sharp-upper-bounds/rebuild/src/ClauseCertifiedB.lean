import ClauseOccurrenceCap
import ClauseOuterPorts
import CPThinSchedule

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files

def certifiedB (k n : Nat) :=
  occurrenceCap (2^(ETHSharpOuter.ThinSparse.safetyExponent k+2)) k n

set_option maxHeartbeats 2000000 in
theorem actual_canonical_B (k : Nat) :
    Prints (fun s : {a : Nat × SharpUpper.Canonical.Rows // 0<a.1} =>
      SharpUpper.Canonical.source s.val.1 s.val.2)
      (fun s=>tally (certifiedB k s.val.1)) := by
  let α := {a : Nat × SharpUpper.Canonical.Rows // 0<a.1}
  let src := fun s : α=>SharpUpper.Canonical.source s.val.1 s.val.2
  have read : Prints src (fun s=>tally s.val.1) :=
    SharpUpper.Canonical.Physical.CPCursor.prints_dimensions_and_body.first.reindex
      (fun s : α=>s.val)
  exact print_occurrence_cap src (fun s=>s.val.1) (fun s=>s.property) read
    (2^(ETHSharpOuter.ThinSparse.safetyExponent k+2)) k

theorem actual_retained_tagged_basis {α : Type} (src : α→Word)
    (k : Nat) (cnf : α→{a : Nat × SharpUpper.Canonical.Rows // 0<a.1})
    (p : Prints src (fun x=>SharpUpper.Canonical.source (cnf x).val.1 (cnf x).val.2))
    (basis : α→Word) (b : Prints src basis) :
    Prints src (fun x=>pair (tally (certifiedB k (cnf x).val.1)) (basis x)) :=
  (p.then_ ((actual_canonical_B k).reindex cnf)).both b

theorem certifiedB_bounds_sparse_leaves {V : Type} [Fintype V] [DecidableEq V]
    (F G : Paper7.MainSparse.Form V) (k : Nat) (hk : 0<k)
    (width : Paper7.MainSparse.widthAtMost F k)
    (leaf : G ∈ (Paper7.MainSparse.sparsify F k
      (ETHSharpOuter.sourceParameter k (Fintype.card V))).leaves)
    (v : V) : Paper7.MainSparse.occurrence G (v,false) +
      Paper7.MainSparse.occurrence G (v,true) ≤ certifiedB k (Fintype.card V) :=
  ETHSharpOuter.tree_terminal_occurrence F G k hk width leaf v

#print axioms actual_canonical_B
#print axioms actual_retained_tagged_basis
#print axioms certifiedB_bounds_sparse_leaves
end SharpETH.GeneralSender.ClauseBank

