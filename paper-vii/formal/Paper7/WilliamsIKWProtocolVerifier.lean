import Paper7.WilliamsIKWProtocolRows
import Paper7.WilliamsIKWTranscriptProtocolShape

/-! A single deterministic ordinary polynomial-time verifier reads the
exact bytes from ProtocolInterface. It accepts precisely when all the
integer sum-check equations hold on that very challenge sequence. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment.Run
open WilliamsHierarchy WilliamsTableau CircuitLanguages ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch SumCheck
variable {L:Language} {P:Plan L}
def passes (u:Run P) : Prop := check u.e u.a_ [] 0 (List.ofFn u.r)
theorem tested : SparseLogic.Test (tape (P:=P)) passes := by
  have row:SparseLogic.Test (slotFile (P:=P)) (fun v=>leftValue v=rightValue v) := WordBits.equal_ left_file right_file left_fit right_fit
  have all_:=SparseLogic.everyRow (plus (r_ (P:=P)) (const _ 1)) row
  apply SparseLogic.replace all_;intro u
  rw [passes,Stages.local_checks]
  constructor
  · intro h i
    let j:Fin (u.R+1):=⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
    have eq_:=h j
    rw [left_stage,right_stage] at eq_;exact eq_
  · intro h i
    let j:Fin ((List.ofFn u.r).length+1):=⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
    exact (left_stage ⟨u,i⟩).trans ((h j).trans (right_stage ⟨u,i⟩).symm)
theorem physical (P:Plan L) : ∃V:ReductionLanguages.Verifier,∀u:Run P,
    Accepts V.decider (CircuitLanguages.Fields.word u.tape) ↔ u.passes := by
  obtain ⟨V,actual⟩:=WilliamsTableau.verifier_of_file (Capped.totalize (tested (P:=P)))
  exact ⟨V,fun u=>(actual u).trans SparseLogic.yes⟩

theorem interface (P:Plan L) : ∃V:ReductionLanguages.Verifier,∀(S:Shape),S.rounds=P.rounds→
    ∀(x:Input)(Q:ℕ)(two:2≤Q)(m:ProofBytes S x.1 Q)(r:Challenges S x.1 Q),
      accepted S V x Q m r ↔ Transcript.ProtocolShape.pass P (Transcript.ProtocolShape.sourceCase x Q two m) (List.ofFn r) := by
  obtain ⟨V,actual⟩:=physical P
  refine ⟨V,?_⟩
  intro S h x Q two m r
  let a:Case:=Transcript.ProtocolShape.sourceCase x Q two m
  let r':Challenges (Transcript.shell P.rounds) x.1 Q:=fun i=>r (Fin.cast (congrArg (fun p:Polynomial=>p.at_ x.1) h.symm) i)
  let u:Run P:=⟨a,r'⟩
  have rows:List.ofFn r'=List.ofFn r:=by
    apply List.ext_getElem
    · simp only [List.length_ofFn,Transcript.shell,h]
    · intro i hi hj;simp [r']
  have spelling:challengeFile r'=challengeFile r:=by
    exact (Transcript.row_bytes Q r').symm.trans ((congrArg (Transcript.bytes Q) rows).trans (Transcript.row_bytes Q r))
  have name:u.tape=WilliamsIKW.file S x Q m r:=by
    change Files.pair _ (Files.pair _ (Files.pair _ (challengeFile r')))=Files.pair _ (Files.pair _ (Files.pair _ (challengeFile r)))
    rw [spelling];rfl
  have run_:=actual u;rw [name] at run_
  apply run_.trans
  change check _ _ [] 0 (List.ofFn r') ↔ check _ _ [] 0 (List.ofFn r)
  rw [rows];rfl
end Paper7.WilliamsIKW.Deployment.Run
#print axioms Paper7.WilliamsIKW.Deployment.Run.physical
#print axioms Paper7.WilliamsIKW.Deployment.Run.interface

