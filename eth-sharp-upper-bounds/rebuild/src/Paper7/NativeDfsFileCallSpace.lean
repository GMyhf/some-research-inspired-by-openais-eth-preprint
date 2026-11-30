import Paper7.CircuitLanguageTapeHandoff
import Paper7.CircuitBlocksLocalExtractSpace

/-! Sequential composition of two complete standard-file computations
on their actual tapes. Time is additive, while every head in either
stage is measured with the maximum of the two certified space bounds. -/
namespace Paper7.NativeDfsControl.FileCall
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def Returns (D:Decider) (o:Fin D.k) (x y:Input) (t w:ℕ):Prop:=
  let S:=run D.machine (D.initial x) t
  D.stopped S ∧ S.head o=0 ∧ (∀z b,S.tape o z b=RawWriter.sourceCell y z b) ∧ Contained D.machine (D.initial x) t w

theorem from_clock (D:Decider) (o:Fin D.k) (x y:Input) (t:ℕ)
    (h:let S:=run D.machine (D.initial x) t
      D.stopped S ∧ S.head o=0 ∧ ∀z b,S.tape o z b=RawWriter.sourceCell y z b):
    Returns D o x y t t:=by
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro j hj i;have range_:=reach D.machine (D.initial x) j i
  change 0-(j:ℤ)≤_ ∧ _≤0+(j:ℤ) at range_;exact ⟨by omega,by omega⟩

theorem executed (D:Decider) (o:Fin D.k) (V:Decider) (r:Fin V.k) (x y z:Input) (t u P W:ℕ)
    (first:Returns D o x y t P) (second:Returns V r y z u W):
    ∃j≤t+1+u,Returns (call D o V) (Preparation.slot o r) x z j (max P W):=by
  let E:=extended D V.k;let L:=leftLayout D.k V.k;let Q:=rightLayout o V.k
  let R:=Placement.machine Q (.refl 2) V.machine;let C:=run E.machine (E.initial x) t;let S:=Sequential.transfer V.control C
  obtain ⟨ls,lh,lf,la⟩:=first;obtain ⟨rs,rh,rf,ra⟩:=second
  have input:Placement.restrict Q (.refl 2) S=V.initial y:=by
    have use:=prepared_input D o V x (Fields.bits y) t lh (fun a b=>by rw [Fields.word_bits];exact lf a b)
    rw [Fields.word_bits] at use;exact use
  have origin_:Placement.restrict L (.refl 2) (E.initial x)=D.initial x:=extended_start D V.k x
  have left:Placement.restrict L (.refl 2) C=run D.machine (D.initial x) t:=
    (Placement.run_exact ..).trans (congrArg (fun a=>run D.machine a t) origin_)
  have stopped_:E.machine.table[code (read C)]=none:=(Placement.stopped_exact L (.refl 2) D.machine C).mpr (left.symm ▸ ls)
  have span:Contained E.machine (E.initial x) t P:=by
    have h:=placed_space L (.refl 2) D.machine (E.initial x) t 0 P (fun _=>⟨le_rfl,le_rfl⟩) (origin_.symm ▸ la)
    simpa only [Nat.zero_add] using h
  have right:Placement.restrict Q (.refl 2) (run R S u)=run V.machine (V.initial y) u:=
    (Placement.run_exact ..).trans (congrArg (fun a=>run V.machine a u) input)
  have rsp:Contained R S u (max P W):=by
    intro j hj i
    cases use:Q.lookup i with
    | none=>
      have hold: (run R S j).head i=S.head i:=(blank_preserved Q V.machine S j i use).1
      rw [hold];have range_:=span t le_rfl i
      change -(P:ℤ)≤S.head i ∧ S.head i≤(P:ℤ) at range_
      exact ⟨by omega,by omega⟩
    | some l=>
      have origin:=congrArg (fun c=>c.head l) (Placement.run_exact Q (.refl 2) V.machine S j)
      change (run R S j).head (Q.slot l)=(run V.machine (Placement.restrict Q (.refl 2) S) j).head l at origin
      rw [Q.slot_lookup i l use,input] at origin;rw [origin]
      have range_:=ra j hj l;exact ⟨by omega,by omega⟩
  obtain ⟨j,cost,all_,final_⟩:=sequential_space E.machine R V.control (fun _=>false) (E.initial x) t u P (max P W) span stopped_ rsp
  let end_:=run (call D o V).machine ((call D o V).initial x) j
  have answer:end_=Sequential.rightState C.register (run R S u):=final_
  refine ⟨j,cost,?_,?_,?_,?_⟩
  · change (call D o V).machine.table[code (read end_)]=none
    rw [answer];apply (Sequential.right_stopped ..).mpr
    exact (Placement.stopped_exact Q (.refl 2) V.machine _).mpr (right.symm ▸ rs)
  · change end_.head (Preparation.slot o r)=0;rw [answer]
    exact (congrArg (fun c=>c.head r) right).trans rh
  · intro a b;change end_.tape (Preparation.slot o r) a b=_;rw [answer]
    exact (congrArg (fun c=>c.tape r a b) right).trans (rf a b)
  · rw [max_eq_right (Nat.le_max_left P W)] at all_
    exact all_

end Paper7.NativeDfsControl.FileCall
#print axioms Paper7.NativeDfsControl.FileCall.executed
