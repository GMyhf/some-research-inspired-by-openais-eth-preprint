import Paper7.CircuitLanguageScratchExport

/-! Write the record terminator at the first actual blank, include
that cell in the visited region, and enter the physical cleanup with
an explicit bound on every head and both endpoints. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem enter_left (D : Decider) (out : Fin D.k) (B : Store (Fin D.k)) (E : Extent D.k)
    (q text word : Word) (i : ℤ) (r : Fin D.q→Bool) (cov : Covers B E)
    (cells : ∀j b,B.tape out (B.head out+j) b=RawWriter.sourceCell (Fields.word word) j b)
    (o : Fin D.k→ℤ) (n : ℕ) (span : Span E o n) :
    let current:=positioned B (raised out B.head word.length)
    let F:=expand E current.head
    Covers current F ∧ Span F o (n+1) ∧
    travel D out (framed (files q text i) B (flags E) emit r) (framed (files q (text++record word) i) current (flags F) left r)
      (2*word.length+1) := by
  let current:=positioned B (raised out B.head word.length)
  let F:=expand E current.head
  have at_ : current.head out=B.head out+word.length := if_pos rfl
  have other (h : Fin D.k) (diff : h≠out) : current.head h=B.head h := if_neg diff
  have next : current.head out≤E.right out+1 := by
    rw [at_]
    by_cases empty : word.length=0
    · rw [empty];have old:=cov.1 out;omega
    · let j:=word.length-1
      have live : j<(Fields.word word).1 := by change word.length-1<word.length;omega
      have yes := (cells (j:ℤ) 1).trans (at_cell (Fields.word word) j live).2
      have right : B.head out+j≤E.right out := by
        by_contra bad;have false_:=cov.2 out (B.head out+j) 1 (Or.inr (by omega));rw [yes] at false_;contradiction
      dsimp only [j] at right;omega
  have near (h : Fin D.k) : E.left h-1≤current.head h ∧ current.head h≤E.right h+1 := by
    have old:=cov.1 h
    by_cases same:h=out
    · subst h;exact ⟨by rw [at_];omega,next⟩
    · rw [other h same];omega
  have covered : Covers current F := by
    refine ⟨fun h=>⟨min_le_right ..,le_max_right ..⟩,?_⟩
    intro h z b outside
    apply cov.2 h z b
    change z<min _ _ ∨ max _ _<z at outside
    rcases outside with z|z
    · exact Or.inl (z.trans_le (min_le_left ..))
    · exact Or.inr ((le_max_left ..).trans_lt z)
  have extended : update current.head (flags E) (markOne out)=flags F := by
    funext h z b
    by_cases same:h=out
    · subst h
      have yes : markOne out out=some (solid true) := if_pos rfl
      simp only [update,yes,Option.elim_some,solid,flags,F,expand]
      exact mark_extend _ _ _ _ (near out).1 (near out).2
    · have no : markOne out h=none := if_neg same
      have across:=cov.1 h
      rw [←other h same] at across
      simp only [update,no,Option.elim_none,flags,F,expand,min_eq_left across.1,max_eq_left across.2]
      by_cases hit:z=current.head h <;>simp [hit]
  let y:=text++pairs word
  let v:=scanned (joined (files q y i) current (flags E))
  have no : v (work out) 1=false := by
    change B.tape out (current.head out) 1=false
    rw [at_,cells,raw_blank]
  have f : command D out emit r v=some (event left r v (external 1 2 (some false)) idle (markOne out)) := by
    change (if v (work out) 1 then _ else _)=_;rw [no];rfl
  have last:=moved D out _ current _ emit left r r _ idle _ f
  rw [ex_write,still,extended,show i+displacement 1=i by simp [displacement]] at last
  have path:=join (all_bits D out B E q text word i r cov cells) last
  exact ⟨covered,span_next E current.head o n span near,by simpa only [y,record,List.append_assoc] using path⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.enter_left
