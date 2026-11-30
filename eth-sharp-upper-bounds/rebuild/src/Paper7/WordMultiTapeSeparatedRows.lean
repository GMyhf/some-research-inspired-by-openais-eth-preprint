import Paper7.WordMultiTapeFlatBlock

/-! A flat batch may write below its source bank. Distinct outputs and
disjoint source addresses make all right sides read their entry bits.
This applies to every LUT, including a constant glyph. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter

theorem unchanged_at (rs : List Row) (old : ℤ→Bool) (i : ℕ) (miss:∀r∈rs,i≠r.dst):
    rows 0 old rs i=old i:=by
  induction rs generalizing old with
  | nil=>rfl
  | cons r rs ih=>exact (ih _ (fun t h=>miss t (List.mem_cons_of_mem _ h))).trans (other_write old r i (miss r List.mem_cons_self))

theorem separated_rows (rs : List Row) (old : ℤ→Bool)
    (safe:∀r∈rs,∀s∈rs,r.first≠s.dst ∧ r.second≠s.dst)
    (unique_:∀r∈rs,∀s∈rs,r.dst = s.dst → r = s) :
    ∀r∈rs,rows 0 old rs r.dst=readRow r old:=by
  induction rs generalizing old with
  | nil=>simp
  | cons a rs ih=>
    let m:=writeRow 0 old a
    have unmodified (r : Row) (h:r∈a::rs):readRow r m=readRow r old:=by
      obtain ⟨x,y⟩:=safe r h a List.mem_cons_self
      dsimp only [readRow,m]
      rw [other_write _ _ _ x,other_write _ _ _ y]
    have tail:=ih m (fun r h s p=>safe r (List.mem_cons_of_mem _ h) s (List.mem_cons_of_mem _ p))
      (fun r h s p=>unique_ r (List.mem_cons_of_mem _ h) s (List.mem_cons_of_mem _ p))
    intro r h
    rcases List.mem_cons.mp h with rfl|later
    · by_cases found:r∈rs
      · exact (tail r found).trans (unmodified r List.mem_cons_self)
      · apply (unchanged_at rs m r.dst _).trans (last_write old r)
        intro s p eq
        exact found ((unique_ r List.mem_cons_self s (List.mem_cons_of_mem _ p) eq) ▸ p)
    · exact (tail r later).trans (unmodified r (List.mem_cons_of_mem _ later))

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.separated_rows
