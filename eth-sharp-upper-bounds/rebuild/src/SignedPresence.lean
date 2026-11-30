import PhysicalWordEquality
import CanonicalRowProjection
import NativeProducerAssembly

/-! A raw occurrence scan by the whole signed record, preserving both signs
at one addressed port. It can feed prepared descriptor polarity masks. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (signed)
local notation "cPair" => Paper7.NativeDfsControl.Files.pair

structure SignedProbe where
  p : ClauseAddress
  key : Word
  pos : 0<(p.rows.get p.c).length

def SignedProbe.context (a : SignedProbe) := cPair a.p.source a.key
def SignedProbe.count (a : SignedProbe) := (a.p.rows.get a.p.c).length
def SignedProbe.hit (a : SignedProbe) (j : Nat) : Word :=
  if h : j<a.count then
    if signed ((a.p.rows.get a.p.c).get ⟨j,h⟩)=a.key then [true] else []
  else []

theorem signed_ticks :
    Computes SignedProbe.context (fun a=>NativeDfsBatch.collected a.hit a.count) := by
  let ctx := SignedProbe.context
  let I := Σ a : SignedProbe, Fin a.count
  let x : I → Word := fun a=>cPair (ctx a.1) (tally a.2.val)
  let p := copy x
  let f : I → LiteralAddress := fun a=>⟨a.1.p,a.2⟩
  have literal := (p.first.first.both p.second).computes.then_ (read_literal_pair_row.reindex f)
  have eq := (literal.both p.first.second.computes).then_
    (physical_word_equality (fun a : I=>signed ((a.1.p.rows.get a.1.p.c).get a.2)) (fun a=>a.1.key)).computes
  have cb : Computes x (fun a=>a.1.hit a.2.val) := by
    apply eq.congr
    rintro ⟨a,⟨j,h⟩⟩
    rw [SignedProbe.hit,dif_pos h]
  have loop := collect_rows ctx SignedProbe.count SignedProbe.hit (fun a=>a.pos) cb
  have read := (copy ctx).first.computes.then_ (read_clause_row.reindex SignedProbe.p)
  have frame : Computes ctx (fun a=>cPair (tally a.count)
        (SharpUpper.Canonical.serial ((a.p.rows.get a.p.c).map signed))) := read.congr (fun _=>rfl)
  exact ((copy ctx).computes.both frame.first).then_ loop

theorem signed_tally_empty (a : SignedProbe) :
    (NativeDfsBatch.collected a.hit a.count).length=0 ↔
       ¬∃ c∈a.p.rows.get a.p.c,signed c=a.key := by
  unfold NativeDfsBatch.collected
  rw [List.length_eq_zero_iff,List.flatMap_eq_nil_iff]
  constructor
  · intro h
    rintro ⟨c,hc,e⟩
    obtain ⟨j,hj,r⟩ := List.mem_iff_getElem.mp hc
    have zz := h j (List.mem_range.mpr (show j<a.count from hj))
    rw [SignedProbe.hit,dif_pos (show j<a.count from hj)] at zz
    change (if signed ((a.p.rows.get a.p.c)[j])=a.key then [true] else [])=[] at zz
    rw [r,if_pos e] at zz
    nomatch zz
  · intro h j hj
    have hr := List.mem_range.mp hj
    have no : signed ((a.p.rows.get a.p.c).get ⟨j,hr⟩)≠a.key :=
      fun e=>h ⟨_,List.get_mem ..,e⟩
    rw [SignedProbe.hit,dif_pos hr,if_neg no]

theorem signed_present_flag :
    Computes SignedProbe.context (fun a=>[decide (∃ c∈a.p.rows.get a.p.c,signed c=a.key)]) := by
  classical
  let out := fun a : SignedProbe=>NativeDfsBatch.collected a.hit a.count
  have p := copy out
  apply (signed_ticks.then_ (p.ifEmpty (constant out [false]) (constant out [true])).computes).congr
  intro a
  let S := ∃ c∈a.p.rows.get a.p.c,signed c=a.key
  change (if (out a).length=0 then [false] else [true]) = [decide S]
  have h : (out a).length=0 ↔ ¬S := signed_tally_empty a
  by_cases yes : S
  · rw [if_neg (fun e=>h.mp e yes),decide_eq_true yes]
  · rw [if_pos (h.mpr yes),decide_eq_false yes]

#print axioms signed_ticks
#print axioms signed_tally_empty
#print axioms signed_present_flag
end
end SharpETH.Fixed.Producer
