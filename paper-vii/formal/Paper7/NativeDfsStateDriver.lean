import Paper7.NativeDfsExternalLoop
import Paper7.NativeDfsFileCallSpace

namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def Runs (D:Decider) (o:Fin D.k) (n:ℕ) (states:ℕ→Bits) (T W:ℕ→ℕ) (bit:ℕ→Bool):Prop:=
  bit 0=false ∧ bit n=true ∧ ∀j<n,bit j=false ∧
    FileCall.Returns D o (Fields.word (false::states j)) (Fields.word (bit (j+1)::states (j+1))) (T j) (W j)

theorem framed (D:Decider) (o:Fin D.k) (n:ℕ) (states:ℕ→Bits) (T W:ℕ→ℕ) (bit:ℕ→Bool)
    (live:Runs D o n states T W bit):
    ∃t≤2+spent states T n,FileCall.Returns (device D o) (output D o)
      (Fields.word (source false (states 0))) (Fields.word (source true (states n))) t (max 2 (spaceAt states W n)):=by
  let Z:=device D o;let M:=table D o;let x:=source false (states 0);let y:=source true (states n)
  let I:=Z.initial (Fields.word x);let r:Fin (FixedOrigin.binary D o).q→Bool:=fun _=>false
  obtain ⟨u,hu,carry,entry⟩:=travel D o r start x [] x false 2 (checked false (states 0))
  have opened:I=Sequential.leftState r (stage D.k start x []):=boot D o x
  have start_:run M I u=Sequential.leftState r (stage D.k issue x []):=(congrArg (fun a=>run M a u) opened).trans entry
  obtain ⟨v,hv,c,held,answer⟩:=suffix D o n states T W bit live.1 live.2.2 r
  rw [live.2.1] at answer
  let final_:=Sequential.leftState c (stage D.k done_ y [])
  have endpoint:run M I (u+v)=final_:=(Sequential.run_add M I u v).trans ((congrArg (fun a=>run M a v) start_).trans answer)
  refine ⟨u+v,by omega,?_,?_,?_,?_⟩
  · change M.table[code (read (run M I (u+v)))]=none
    rw [endpoint];apply Subroutine.caller_stopped;exact placed_stop D.k true _ [];rfl
  · change (run M I (u+v)).head (output D o)=0
    rw [endpoint];change (large D.k (state done_ 0 (atHome y []))).head (output D o)=0
    exact congrFun (large_head D.k done_ y []) (output D o)
  · intro z b;change (run M I (u+v)).tape (output D o) z b=_
    rw [endpoint];change (large D.k (state done_ 0 (atHome y []))).tape (output D o) z b=_
    rw [large_tape];rfl
  · exact Subroutine.joined_space M I _ u v 2 (spaceAt states W n) start_ (opened.symm ▸ carry) held

end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.framed
