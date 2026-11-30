import LiteralOccurrenceScan

/-! Occurrence totals for equality chains: scan the actual ragged input row
ordinals, retaining one tick per clause, not one per signed occurrence. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical (cpInput Rows)
local notation "cPair" => Paper7.NativeDfsControl.Files.pair
local notation "cTally" => Paper7.NativeDfsControl.Files.tally

def ProbeClause.ticks (a : ProbeClause) : Word :=
  NativeDfsBatch.collected a.rowHit a.count

theorem ticks_true_iff (a : ProbeClause) :
    true ∈ a.ticks ↔ ∃ c ∈ a.p.rows.get a.p.c, c/2=a.variableId := by
  unfold ProbeClause.ticks NativeDfsBatch.collected
  constructor
  · intro ht
    obtain ⟨j,hj,g⟩ := List.mem_flatMap.mp ht
    let h := List.mem_range.mp hj
    have hboth : a.rowHit j =
        if ((a.p.rows.get a.p.c).get ⟨j,h⟩)/2=a.variableId then [true] else [] := dif_pos h
    rw [hboth] at g
    refine ⟨(a.p.rows.get a.p.c).get ⟨j,h⟩,List.get_mem ..,?_⟩
    split at g
    · assumption
    · exact False.elim (List.not_mem_nil g)
  · rintro ⟨c,hc,h⟩
    obtain ⟨j,hj,hc'⟩ := List.mem_iff_getElem.mp hc
    refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩
    have jrange : j<a.count := hj
    rw [ProbeClause.rowHit,dif_pos jrange]
    change true ∈ (if (a.p.rows.get a.p.c)[j]/2=a.variableId then [true] else [])
    rw [hc',if_pos h]
    exact List.mem_cons_self

theorem ticks_only_true (a : ProbeClause) (b : Bool) (h : b ∈ a.ticks) : b=true := by
  unfold ProbeClause.ticks NativeDfsBatch.collected at h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  have hp := List.mem_range.mp hj
  simp only [ProbeClause.rowHit,dif_pos hp] at h
  split at h <;> simp_all

/-- A compiled actual one-clause indicator. Even if both signs of a variable
occur, the clause contributes exactly one tick to its equality chain. -/
theorem once_per_clause :
    Computes ProbeClause.context
      (fun a=>if ∃ c∈a.p.rows.get a.p.c, c/2=a.variableId then [true] else []) := by
  classical
  have test := (copy ProbeClause.ticks).ifEmpty
    (constant ProbeClause.ticks []) (constant ProbeClause.ticks [true])
  apply (prepare_count_probe.then_ test.computes).congr
  intro a
  change (if a.ticks.length=0 then [] else [true])=_
  have hn : a.ticks.length=0 ↔ ¬ (∃ c∈a.p.rows.get a.p.c,c/2=a.variableId) := by
    rw [← ticks_true_iff]
    constructor
    · intro h
      rw [List.length_eq_zero_iff.mp h]
      simp
    · intro h
      apply List.length_eq_zero_iff.mpr
      cases he : a.ticks with
      | nil => rfl
      | cons b bs =>
        have hb : b ∈ a.ticks := by rw [he]; exact List.mem_cons_self
        have htrue := ticks_only_true a b hb
        rw [htrue] at hb
        exact False.elim (h hb)
  by_cases pe : (∃ c ∈ a.p.rows.get a.p.c, c/2=a.variableId)
  · rw [if_pos pe,if_neg (fun h=>hn.mp h pe)]
  · rw [if_neg pe,if_pos (hn.mpr pe)]

structure VariablePrefix where
  n : Nat
  k : Nat
  rows : Rows
  variableId : Nat
  limit : Nat
  prefixPositive : 0<limit
  prefixFits : limit≤rows.length
  rowsNonempty : ∀ c : Fin rows.length, 0<(rows.get c).length

def VariablePrefix.context (a : VariablePrefix) := cPair (cpInput a.n a.k a.rows) (cTally a.variableId)

noncomputable def VariablePrefix.answerAt (a : VariablePrefix) (j : Nat) : Word := by
  classical
  exact if h:j<a.rows.length then
    if ∃ c∈a.rows.get ⟨j,h⟩,c/2=a.variableId then [true] else []
  else []

/-- Actual CP74 bounded outer iteration, not an uncharged materialized
vector of row-occurrence statistics. The prefix bound is on actual rows. -/

theorem count_variable_prefix :
    Computes (fun a : VariablePrefix=>cPair a.context (cTally a.limit))
      (fun a=>NativeDfsBatch.collected a.answerAt a.limit) := by
  apply collect_rows VariablePrefix.context VariablePrefix.limit VariablePrefix.answerAt
    (fun a=>a.prefixPositive)
  let I := Σ a : VariablePrefix, Fin a.limit
  let src : I → Word := fun a=>cPair a.1.context (cTally a.2.val)
  let p := copy src
  have prep := (p.first.first.both p.second).both p.first.second
  let f : I → ProbeClause := fun a =>
    let j : Fin a.1.rows.length := ⟨a.2.val,a.2.isLt.trans_le a.1.prefixFits⟩
    ⟨⟨a.1.n,a.1.k,a.1.rows,j⟩,a.1.variableId,a.1.rowsNonempty j⟩
  exact (prep.computes.then_ (once_per_clause.reindex f)).congr (fun a=>by
    simp only [Function.comp_apply,VariablePrefix.answerAt,dif_pos (a.2.isLt.trans_le a.1.prefixFits),f])

#print axioms ticks_true_iff
#print axioms ticks_only_true
#print axioms once_per_clause
#print axioms count_variable_prefix
end
end SharpETH.Fixed.Producer

