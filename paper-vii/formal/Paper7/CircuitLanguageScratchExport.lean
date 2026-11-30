import Paper7.CircuitLanguageScratchLoadCells

/-! Export each actual present output cell to its own marked-bit
record. Scratch marks already cover all occupied output cells; the
one blank read to end the record extends the interval by at most one. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem flag_kept (B : Store (Fin k)) (E : Extent k) (out : Fin k)
    (inside : E.left out≤B.head out ∧ B.head out≤E.right out) :
    update B.head (flags E) (markOne out)=flags E := by
  funext i z b
  by_cases same : i=out
  · subst i
    change (if z=B.head out then _ else _)=_
    have marked : markOne out out=some (solid true) := if_pos rfl
    rw [marked]
    by_cases hit : z=B.head out
    · subst z;rw [if_pos rfl];exact (decide_eq_true inside).symm
    · rw [if_neg hit]
  · have absent : markOne out i=none := if_neg same
    simp only [update,absent,Option.elim_none]
    by_cases eq:z=B.head i <;>simp [eq]

theorem output_move (B : Store (Fin k)) (out : Fin k) (j : ℕ) :
    change (positioned B (raised out B.head j)) (selected out 2)=positioned B (raised out B.head (j+1)) := by
  unfold selected
  rw [show (fun i : Fin k=>if i=out then (none:Option Glyph) else none)=fun _=>none by simp,move_only]
  unfold positioned
  congr 1
  funext i;by_cases same:i=out <;>simp [raised,same,displacement,add_assoc]

theorem write_bit (D : Decider) (out : Fin D.k) (B : Store (Fin D.k)) (E : Extent D.k)
    (q text : Word) (i : ℤ) (r : Fin D.q→Bool) (j : ℕ) (z : Bool)
    (present : B.tape out (B.head out+j) 1=true) (raw : B.tape out (B.head out+j) 0=z) (cov : Covers B E) :
    let current:=positioned B (raised out B.head j)
    travel D out (framed (files q text i) current (flags E) emit r)
      (framed (files q (text++[true,z]) i) (positioned B (raised out B.head (j+1))) (flags E) emit r) 2 := by
  let current:=positioned B (raised out B.head j)
  let v:=scanned (joined (files q text i) current (flags E))
  have hh : raised out B.head j out=B.head out+j := if_pos rfl
  have hit : v (work out) 1=true := by change B.tape out (raised out B.head j out) 1=true;rw [hh,present]
  have covered : E.left out≤current.head out ∧ current.head out≤E.right out := by
    change E.left out≤raised out B.head j out ∧ raised out B.head j out≤E.right out
    rw [hh];by_contra bad
    have fake:=cov.2 out (B.head out+j) 1 (by omega)
    rw [present] at fake;contradiction
  have f : command D out emit r v=some (event bit r v (external 1 2 (some true)) idle (markOne out)) := by
    change (if v (work out) 1 then _ else _)=_;rw [hit];rfl
  have S:=moved D out _ current _ emit bit r r _ idle _ f
  rw [ex_write,still,flag_kept current E out covered] at S
  have zero : i+displacement 1=i := by simp [displacement]
  rw [zero] at S
  let u:=scanned (joined (files q (text++[true]) i) current (flags E))
  have y : u (work out) 0=z := by change B.tape out (raised out B.head j out) 0=z;rw [hh,raw]
  have g : command D out bit r u=some (event emit r u (external 1 2 (some z)) (selected out 2) noneMarks) := by
    change some (event _ _ _ (external _ _ (some (u (work out) 0))) _ _)=_;rw [y]
  have Q:=moved D out _ current _ bit emit r r _ _ _ g
  have keep : update current.head (flags E) noneMarks=flags E := kept _ _
  rw [ex_write,zero,keep,show change current (selected out 2)=_ from output_move B out j] at Q
  simpa only [List.append_assoc,List.singleton_append] using join S Q

theorem all_bits (D : Decider) (out : Fin D.k) (B : Store (Fin D.k)) (E : Extent D.k)
    (q text word : Word) (i : ℤ) (r : Fin D.q→Bool) (cov : Covers B E)
    (cells : ∀j b,B.tape out (B.head out+j) b=RawWriter.sourceCell (Fields.word word) j b) :
    travel D out (framed (files q text i) B (flags E) emit r)
      (framed (files q (text++pairs word) i) (positioned B (raised out B.head word.length)) (flags E) emit r) (2*word.length) := by
  let S (j : ℕ):=framed (files q (text++pairs (word.take j)) i) (positioned B (raised out B.head j)) (flags E) emit r
  have walk (j : ℕ) (room : j≤word.length) : travel D out (S 0) (S j) (2*j) := by
    induction j with
    | zero=>rfl
    | succ j ih=>
      have in_ : j<(Fields.word word).1 := by change j<word.length;omega
      have hg:=at_cell (Fields.word word) j in_
      have w:=write_bit D out B E q (text++pairs (word.take j)) i r j word[j]
        ((cells j 1).trans hg.2) ((cells j 0).trans hg.1) cov
      have step : travel D out (S j) (S (j+1)) 2 := by
        simpa only [S,List.take_succ_eq_append_getElem (show j<word.length by omega),pairs,List.flatMap_append,
          List.flatMap_singleton,List.append_assoc] using w
      simpa only [Nat.mul_succ] using join (ih (by omega)) step
  have zero : raised out B.head 0=B.head := by funext h;simp [raised]
  simpa [S,pairs,zero,positioned] using walk word.length le_rfl

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.all_bits
