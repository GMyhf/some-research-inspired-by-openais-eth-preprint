import SharpFlowerTotalStream
import SharpFlowerOptimalNormalize
import SharpFlowerOptimalPrepared

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.MainSparse
open ETHSharpOuter.SparseDfs

namespace CanonicalStreamExact
variable {k : ℕ}

structure Legal where
  vars : ℕ
  M : ℕ
  mpos : 0<M
  fuel : ℕ
  rest : List Bool
  add : Addition
  rows : List (Finset (Fin (2*vars)))
  wide : ∀ C∈rows, (C : Finset (Fin (2*vars))).card≤k
  reduced : ∀ C∈rows, ∀ D∈rows, ¬D ⊂ C

def Legal.canonical (x : Legal (k:=k)) : AnyBitmap k := ⟨2*x.vars,x.rows⟩
def Legal.packet (x : Legal (k:=k)) : TotalStream k :=
  TotalStream.ofImage x.vars x.M x.fuel x.mpos x.rest x.add x.rows x.wide x.reduced
def Legal.form (x : Legal (k:=k)) : Form (Fin x.vars) := relabelRows x.rows

theorem Legal.exact_rows (x : Legal (k:=k))
    (h : x.packet.ready) (C : Finset (Fin (2*x.vars))) :
    C∈(x.packet.positive h).x.scan.rows ↔ C∈x.rows :=
  (x.canonical.compact_roundtrip x.wide x.reduced).2 C

theorem Legal.source_form (x : Legal (k:=k)) (h : x.packet.ready) :
    transportForm (x.packet.positive h).x.scan (actualLitEquiv x.vars)=x.form := by
  let tr := transportClause (actualLitEquiv x.vars)
  change relabelRows (x.packet.positive h).x.scan.rows=relabelRows x.rows
  ext C
  let s := C.map (actualLitEquiv x.vars).symm.toEmbedding
  have loc : tr s=C := clause_roundtrip C
  rw [←loc]
  exact (relabel_mem (x.packet.positive h).x.scan.rows s).trans
    ((x.exact_rows h s).trans (relabel_mem x.rows s).symm)

theorem Legal.live_optimum (x : Legal (k:=k)) (h : x.packet.ready)
    (b : (x.packet.positive h).good) :
    let w := (x.packet.positive h).x.winner
    Optimal x.form x.M (w.digits.target,transportClause (actualLitEquiv x.vars) (heart k w.hearth)) := by
  have v := (x.packet.positive h).x.source_branch (actualLitEquiv x.vars)
    (fun C hC=>x.wide C ((x.exact_rows h C).mp hC)) b
  rw [x.source_form h] at v
  exact v

theorem Legal.branch_on_live_nonterminal (x : Legal (k:=k)) (h : x.packet.ready)
    (bad : ∃ c H, violation x.form x.M c H) : (x.packet.positive h).good := by
  by_contra! stop
  have v := (x.packet.positive h).x.source_stop (actualLitEquiv x.vars)
    (fun C hC=>x.wide C ((x.exact_rows h C).mp hC)) stop
  rw [x.source_form h] at v
  obtain ⟨c,H,some_⟩ := bad
  exact v c H some_

theorem Legal.terminal_real_leaf (x : Legal (k:=k))
    (none_ : ∀ c H, ¬violation x.form x.M c H) : x.packet.output=x.packet.lf.output := by
  by_cases h : x.packet.ready
  · have not_good : ¬(x.packet.positive h).good := by
      intro split
      have hit := x.live_optimum h split
      exact none_ _ _ hit.valid
    rw [TotalStream.output,dif_pos h,StreamChoice.output,dif_neg not_good]
    rfl
  · exact dif_neg h

#print axioms Legal.live_optimum
#print axioms Legal.branch_on_live_nonterminal
#print axioms Legal.terminal_real_leaf
end CanonicalStreamExact
end ETHSharpOuter.SparseDfs.Flower


