import SharpFixedPortableEnd
import CanonicalRowsPrints
import Paper7.NativeDfsPolynomialFiles

namespace SharpETH.Fixed.ZeroCanonical
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical SharpUpper.Canonical.Physical.CPCursor
open scoped Classical

/-- Exact row witness required of the normalized formula, including preservation
of an empty clause. A raw row list can have duplicates. -/
def normalizedAtZero (rows : Rows) (F : Formula (Fin 0)) : Prop :=
  (∀ r ∈ rows, r=[]) ∧ ∀ C : Clause (Fin 0), C∈F ↔ ∃ r∈rows, r=[] ∧ C=∅

def reply (rows : Rows) : List Bool := if rows=[] then [true] else [false]

theorem empty_normalized (rows : Rows) (F : Formula (Fin 0))
    (h : normalizedAtZero rows F) : F=∅ ↔ rows=[] := by
  constructor
  · intro e
    cases rows with
    | nil => rfl
    | cons r rs =>
      have hr : r∈r::rs := List.mem_cons_self ..
      have q := (h.2 (∅ : Clause (Fin 0))).mpr ⟨r,hr,h.1 r hr,rfl⟩
      rw [e] at q
      simp at q
  · intro e
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hm
    obtain ⟨r,hr,_,_⟩ := (h.2 C).mp hm
    rw [e] at hr
    simp at hr

theorem source_zero_count (F : Formula (Fin 0)) :
    sourceCount F = if F=∅ then 1 else 0 := by
  classical
  by_cases h : F=∅
  · rw [if_pos h]
    let e : {a : (Fin 0→Bool) // sourceOK F a} ≃ Unit :=
      ⟨fun _=>(),fun _=>⟨Fin.elim0, by
        intro C
        have hm := Finset.card_pos.mpr (show F.Nonempty from ⟨C.val,C.property⟩)
        simp [h] at hm⟩,
       fun a=>Subtype.ext (funext (fun i=>i.elim0)),fun _=>rfl⟩
    simpa only [sourceCount,Fintype.card_unit] using Fintype.card_congr e
  · rw [if_neg h]
    have hn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
    letI : IsEmpty {a : (Fin 0→Bool) // sourceOK F a} :=
      ⟨fun a=>by
        obtain ⟨C,hC⟩ := hn
        obtain ⟨l,_,_⟩ := a.property ⟨C,hC⟩
        exact l.1.elim0⟩
    exact Fintype.card_eq_zero

def oneBit (m : ℕ) : List Bool := if m=0 then [false] else [true]

theorem zero_reply_exact (rows : Rows) (F : Formula (Fin 0)) (h : normalizedAtZero rows F) :
    reply rows=oneBit (sourceCount F) := by
  rw [source_zero_count]
  simp only [reply,oneBit,empty_normalized rows F h]
  split <;> decide

theorem prints_zero_reply : Prints (fun rows : Rows=>source 0 rows) reply := by
  let src := fun rows : Rows=>source 0 rows
  have rowCount : Prints src (fun rows=>Paper7.NativeDfsControl.Files.tally rows.length) :=
    prints_row_count.reindex (fun rows : Rows=>(0,rows))
  apply (rowCount.ifEmpty (constant src [true]) (constant src [false])).congr
  intro rows
  simp [Paper7.NativeDfsControl.Files.tally,reply]

theorem computes_zero_reply : Computes (fun rows : Rows=>source 0 rows) reply :=
  prints_zero_reply.computes

/-- The same real ordinary machine works for each compatible normalized
Finset; the machine only reads the original canonical source word. -/
theorem computes_normalized_zero :
    Computes (fun i : {x : Rows × Formula (Fin 0) // normalizedAtZero x.1 x.2} =>
      source 0 i.val.1) (fun i=>oneBit (sourceCount i.val.2)) :=
  (computes_zero_reply.reindex (fun (i : {x : Rows × Formula (Fin 0) // normalizedAtZero x.1 x.2})=>i.val.1)).congr
    (fun i=>zero_reply_exact i.val.1 i.val.2 i.property)

#print axioms empty_normalized
#print axioms source_zero_count
#print axioms zero_reply_exact
#print axioms prints_zero_reply
#print axioms computes_zero_reply
#print axioms computes_normalized_zero
end
end SharpETH.Fixed.ZeroCanonical

