import Paper7.NativeDfsExternalCycle

namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def spent (state_:ℕ→Bits) (cost:ℕ→ℕ) (n:ℕ):ℕ:=
  ((List.range n).map (fun j=>fee (state_ j) (state_ (j+1)) (cost j))).sum
def spaceAt (state_:ℕ→Bits) (cost:ℕ→ℕ) (n:ℕ):ℕ:=
  ((List.range n).map (fun j=>room (state_ j) (state_ (j+1)) (cost j))).foldl max 0

theorem suffix (D:Decider) (o:Fin D.k) (n:ℕ) (states:ℕ→Bits) (T W:ℕ→ℕ)
    (bit:ℕ→Bool) (first:bit 0=false)
    (ok:∀j<n,bit j=false ∧
      let I:=D.initial (Fields.word (false::states j));let S:=run D.machine I (T j)
      D.stopped S ∧ S.head o=0 ∧
        (∀z l,S.tape o z l=Relativized.RawWriter.sourceCell (Fields.word (bit (j+1)::states (j+1))) z l) ∧
        Contained D.machine I (T j) (W j)) (b:Fin (FixedOrigin.binary D o).q→Bool):
    ∃u≤spent states T n,∃c,Contained (table D o) (Sequential.leftState b (stage D.k issue (source false (states 0)) []))
      u (spaceAt states W n) ∧
      run (table D o) (Sequential.leftState b (stage D.k issue (source false (states 0)) [])) u=
        Sequential.leftState c (stage D.k (verdict (bit n)) (source (bit n) (states n)) []):=by
  let E:=table D o;let I:=Sequential.leftState b (stage D.k issue (source false (states 0)) [])
  induction n with
  | zero=>
    refine ⟨0,le_rfl,b,?_,?_⟩
    · intro u hu i;have eq_:u=0:=by omega
      subst u;change -(0:ℤ)≤(stage D.k issue _ []).head i ∧ (stage D.k issue _ []).head i≤(0:ℤ)
      rw [show (stage D.k issue (source false (states 0)) []).head=fun _=>0 from large_head ..]
      exact ⟨le_rfl,le_rfl⟩
    · rw [first];rfl
  | succ n ih=>
    obtain ⟨u,cost,c,used,at_⟩:=ih (fun j hj=>ok j (by omega))
    obtain ⟨prev,stop,home,file,space⟩:=ok n (by omega)
    rw [prev] at at_
    obtain ⟨v,step_,c',within,arrived⟩:=round_ D o c (states n) (states (n+1)) (bit (n+1)) (T n) (W n)
      ⟨stop,home,file⟩ space
    have total:=Subroutine.joined_space E I _ u v _ _ at_ used within
    have clocks:spent states T (n+1)=spent states T n+fee (states n) (states (n+1)) (T n):=by
      simp only [spent,List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    have region:spaceAt states W (n+1)=max (spaceAt states W n) (room (states n) (states (n+1)) (W n)):=by
      simp only [spaceAt,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨u+v,by rw [clocks];omega,c',region.symm ▸ total,?_⟩
    rw [Sequential.run_add,at_];exact arrived

end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.suffix
