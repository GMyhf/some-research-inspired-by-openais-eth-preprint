import Paper7.BackdoorPhysicalSearchLayout

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation PermissionBareRecordRelation NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def outputPlan (N R S:Term k):Plan k:=
  let f:=flag N R S
  .seq (put f) (.guard_ f (interval (endMask N R S) (Branches.State.wide N)))

theorem output_text (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n) (N R S:Term k) (v:Fin k→ℕ)
    (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length):
    let cap:=(capacity N R S).eval v;let m:=memory (marked L A st++reply L st.1)
    text_ cap m cap (outputPlan N R S) v=response L st.1:=by
  classical
  let ys:=reply L st.1;let m:=memory (marked L A st++ys);let cap:=(capacity N R S).eval v
  let f:=flag N R S;let W:=Branches.State.wide N;let a:=endMask N R S;let p:=(Explicit.Original.payload L A).length
  have g:=geometry L A N R S v hn hr hs
  have test_:f.holds v m cap ↔ st.1=true:=flag_value L A st ys N R S v hn hr hs
  have bit_:text_ cap m cap (put f) v=[st.1]:=by rw [one_];apply congrArg (fun b:Bool=>[b]);rw [Bool.eq_iff_iff,decide_eq_true_eq];exact test_
  change text_ cap m cap (Plan.seq (put f) (.guard_ f (interval a W))) v=response L st.1
  rw [text_,bit_,text_];by_cases hit:st.1=true
  · have size:ys.length=n+1:=by simp only [ys,reply,hit,ite_true,answer,BitStream.low_length,List.length_nil,Nat.add_zero]
    have al:a.eval v=p+1+n:=g.2.2.1
    have room:cap=p+1+n+(n+1)+(r+(occurrences L).length)+1:=g.2.2.2
    have wd:W.eval v=n+1:=congrArg (·+1) hn
    have bytes:text_ cap m cap (interval a W) v=ys:=by
      rw [interval_ _ _ _ _ _ _ (by rw [wd];omega) (by rw [al,wd];omega),al,wd,←size];exact (read L A st ys).2.2.2
    rw [if_pos (test_.mpr hit),bytes];simp only [ys,reply,response,hit,ite_true,List.cons_append,List.nil_append]
  · rw [if_neg (fun y=>hit (test_.mp y))];simp [response,hit]

theorem output_printer:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n),
      f (enriched L A b st (reply L st.1))=Fields.word (response L st.1):=by
  let N:Term 4:=.var 0;let R:Term 4:=.var 1;let S:Term 4:=.var 2
  obtain ⟨D,o,f,C,e,fee,run_⟩:=physical (by decide:4≤252) .empty (outputPlan N R S) (capacity N R S) (capacity N R S)
  refine ⟨D,o,f,C,e,fee,?_⟩;intro n r L A b st
  let v:=Explicit.Original.values n r (occurrences L).length (min b n)
  have p:=run_ v (marked L A st++reply L st.1) (Nat.zero_lt_succ _)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (p.trans (output_text L A st N R S v rfl rfl rfl)))

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.output_printer

