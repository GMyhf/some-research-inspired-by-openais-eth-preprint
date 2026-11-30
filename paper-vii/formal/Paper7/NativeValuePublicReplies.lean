import Paper7.NativeValueRelativeSuffix
import Paper7.NativeValueQueryLists

/-! Join measured public data and real replies before ordinary arithmetic.
If a count function has no set bit at all, its oracle execution is erased
on the same tapes. Thus the result requires no positive-instance promise. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages

theorem OneRound.literals {α:Type} {A:Files.Word→Bool} {src out:α→Files.Word}
    (letters:Bool→Files.Word) (ok:∀b,A (letters b)=b) (h:Computes src out):OneRound A src out:=by
  let calls:=fun a=>(out a).map letters
  have run_:Computes src (fun a=>(out a).flatMap (fun b=>Scratch.Map.record (letters b))):=
    h.then_ (substitute out (fun b=>Scratch.Map.record (letters b))).computes
  refine ⟨calls,run_.congr (fun a=>by simp only [calls,Scratch.Map.records,List.flatMap_map]),?_⟩
  intro a;simp only [calls,List.map_map]
  exact (List.map_congr_left (fun b _=>ok b)).trans (List.map_id _)

theorem OneRound.public_suffix {α:Type} (F:Input→ℕ) {src head response out:α→Files.Word}
    (public_:Prints src head) (h:OneRound (CountBits.oracle F) src response)
    (suffix:Computes (fun a=>pair (head a) (response a)) out):Relative (CountBits.oracle F) src out:=by
  classical
  by_cases live:∃q,CountBits.oracle F q=true
  · obtain ⟨q,hq⟩:=live
    let letters:Bool→Files.Word:=fun b=>if b then q else []
    have ok (b:Bool):CountBits.oracle F (letters b)=b:=by cases b <;> first|rfl|exact hq
    have prefix_:=OneRound.literals letters ok (public_.both (constant src [])).computes
    have all_:OneRound (CountBits.oracle F) src (fun a=>pair (head a) (response a)):=by
      apply (prefix_.append h).congr;intro a
      simp only [Files.pair,Counter.Tagged.pairWord,List.append_assoc,List.nil_append]
    exact all_.after suffix
  · have empty:CountBits.oracle F=fun _=>false:=by
      funext q;cases eq:CountBits.oracle F q with
      | false=>rfl
      | true=>exact (live ⟨q,eq⟩).elim
    have reply:=h.runs
    rw [empty] at reply
    exact Relative.ordinary _ ((public_.both reply.erased).computes.then_ suffix)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.OneRound.public_suffix
