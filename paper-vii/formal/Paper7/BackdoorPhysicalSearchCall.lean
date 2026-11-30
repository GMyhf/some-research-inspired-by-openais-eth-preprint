import Paper7.BackdoorPhysicalSearchSeed
import Paper7.BackdoorPhysicalSearchReply
import Paper7.BackdoorPhysicalSearchSize

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeDfsControl
open WordSimulation.MultiTape CounterCode.Stmt.Emitter RankReduction

theorem trivial_mass:Branches.mass emptyRows ∅=1:=by
  let qs:=compactRows emptyRows ∅ ∅
  have h:= (Physical.Relay.size_bounds qs (leaf emptyRows ∅ ∅)).2.2.2
  have l:qs.length=0:=List.length_ofFn
  have z:Physical.Relay.degreeRank (leaf emptyRows ∅ ∅)=0:=by omega
  simp [Branches.mass,z]

theorem branch_callee:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (st:SearchState n),
    (st.1=true → Low L st.2)→let W:=C*(Explicit.Original.dimension L)^e
    ∃t,t≤charge L st*W ∧ FileCall.Returns D o (request L st) (Fields.word (reply L st.1)) t W:=by
  obtain ⟨D,o,C,e,run_⟩:=Branches.enumerated;refine ⟨D,o,C,e,?_⟩;intro n r L st yes
  by_cases h:st.1=true
  · simpa only [request,reply,charge,h,ite_true] using run_ L st.2 (yes h)
  · have off:st.1=false:=Bool.eq_false_iff.mpr h
    obtain ⟨t,c,g⟩:=run_ emptyRows ∅ (fun i=>i.elim0)
    have blank:(occurrences emptyRows).length=0:=rfl
    have cap:C*(0+0+(occurrences emptyRows).length+1)^e≤C*(Explicit.Original.dimension L)^e:=by
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;rw [blank];change 1≤n+r+(occurrences L).length+1;omega
    simpa only [request,reply,charge,off,Bool.false_eq_true,ite_false,dummy,answer] using
      (show ∃t,t≤Branches.mass emptyRows ∅*(C*(Explicit.Original.dimension L)^e) ∧
          FileCall.Returns D o (Branches.State.file emptyRows ∅ 0 0) (Fields.word (answer emptyRows)) t (C*(Explicit.Original.dimension L)^e) from
        ⟨t,c.trans (Nat.mul_le_mul_left _ cap),Branches.State.wider cap g⟩)

theorem after_reply:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n),
    let W:=C*(Explicit.Original.dimension L)^e;let ans:=reply L st.1
    ∃t≤W,FileCall.Returns D o (paired (enriched L A b st []) ans) (Fields.word (response L st.1)) t W:=by
  obtain ⟨P,i,f,H,h,pre,ext⟩:=PairAppend.append_file (by decide:4≤252) 0
  obtain ⟨Q,j,g,J,d,post,out⟩:=output_printer
  obtain ⟨C,e,exec⟩:=Branches.State.composed P Q i j f g H h J d pre post
  refine ⟨call P i Q,Preparation.slot i j,C,e,?_⟩;intro n r L A b st
  let a:=reply L st.1;let x:=enriched L A b st [];let y:=enriched L A b st a
  have equals:f (paired x a)=y:=by
    have p:=ext (Explicit.Original.values n r (occurrences L).length (min b n)) (marked L A st) a [] rfl
    simpa only [paired,x,y,enriched,List.nil_append,List.append_nil] using p
  have sz:=capacities L A b st
  have z:=exec (n+r+(occurrences L).length) (paired x a) sz.2.2.2.1 (equals ▸ sz.2.2.2.2)
  rw [equals,show g y=Fields.word (response L st.1) from out L A b st] at z;exact z

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.branch_callee
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.after_reply

