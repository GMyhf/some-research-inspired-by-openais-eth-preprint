import CanonicalRowsNormalize
import CanonicalNativePrints

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open Paper7.NativeDfsControl.Files

abbrev body (rows : Rows) := encodeList (encodeList unary) rows

theorem body_inj {a b : Rows} (eq : body a = body b) : a = b := by
  have z : source 0 a = source 0 b := congrArg (unary 0 ++ ·) eq
  have p := congrArg parse z
  rw [parse_source,parse_source,Option.some.injEq,Prod.mk.injEq] at p
  exact p.2

theorem termination_word (w : Word) :
    ∃ out : Word, ∃ t ≤ w.length+1, ∃ pos, out.length ≤ w.length ∧
      Paper7.WordSimulation.MultiTape.run rowTM (rowConfig w 0 .tag []) t =
        rowConfig w pos .done out := by
  obtain ⟨t,ht,p,out,sz,h⟩ := row_terminates w [] [] .tag
  exact ⟨out,t,ht,p,by simpa using sz,by simpa using h⟩

noncomputable def rowValue (w : Word) : Word := by
  classical
  exact if h : ∃ rows, body rows = w then
    tally (Classical.choose h).length
    else Classical.choose (termination_word w)

theorem rowValue_body (rows : Rows) : rowValue (body rows) = tally rows.length := by
  classical
  unfold rowValue
  have h : ∃ v, body v = body rows := ⟨rows,rfl⟩
  rw [dif_pos h,body_inj (Classical.choose_spec h)]

theorem rowValue_runs (w : Word) :
    ∃ t ≤ w.length+1, ∃ pos, (rowValue w).length ≤ w.length ∧
      Paper7.WordSimulation.MultiTape.run rowTM (rowConfig w 0 .tag []) t =
        rowConfig w pos .done (rowValue w) := by
  classical
  by_cases h : ∃ rows, body rows = w
  · obtain ⟨rows,rfl⟩ := h
    rw [rowValue_body]
    refine ⟨(body rows).length,by omega,(body rows).length,?_,?_⟩
    · simpa [tally] using (Nat.le_of_succ_le (encodeList_length (encodeList unary) rows))
    · simpa using count_rows (encodeList unary) rows [] [] []
  · simpa only [rowValue,dif_neg h] using Classical.choose_spec (termination_word w)

theorem normalized_rows : Prints (fun rows : Rows => body rows) (fun rows => tally rows.length) := by
  refine ⟨rowWarm,rowOut,(fun x=>Fields.word (rowValue (Fields.bits x))),4,1,?_,?_⟩
  · intro x
    obtain ⟨t,ht,p,hs,e⟩ := rowValue_runs (Fields.bits x)
    rw [← row_initial] at e
    obtain ⟨u,hu,done⟩ := row_warmed e
    refine ⟨u,?_,done⟩
    have hx : (Fields.bits x).length=x.1 := by cases x; simp [Fields.bits]
    simp only [hx] at ht hs
    simp only [pow_one]
    omega
  · intro rows
    change Fields.word (rowValue (Fields.bits (Fields.word (body rows)))) = Fields.word (tally rows.length)
    rw [Fields.bits_word,rowValue_body]

theorem prints_row_count :
    Prints (fun a : Nat × Rows => source a.1 a.2) (fun a => tally a.2.length) :=
  prints_declared_and_body.second.then_ (normalized_rows.reindex Prod.snd)

theorem prints_both_counts :
    Prints (fun a : Nat × Rows => source a.1 a.2) (fun a => pair (tally a.1) (tally a.2.length)) :=
  prints_declared_count.both prints_row_count

#print axioms normalized_rows
#print axioms prints_row_count
#print axioms prints_both_counts
end SharpUpper.Canonical.Physical.CPCursor
