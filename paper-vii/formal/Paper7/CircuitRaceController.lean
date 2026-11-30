import Paper7.CircuitRaceEarliest
import Paper7.NativeDfsMeasuredIteration

/-! The same controller repeats real candidate rounds until an actual
halt. It starts with a run-time list of original files, and its polynomial
overhead multiplies the earliest halt time. No stopping time is an input. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Scratch.Map (media)

def resident (D:Decider) (U:ℕ):ℕ:=(U+1)*(2*frameSize D U U+1)
def Portfolio.state {D:Decider} {o:Fin D.k} (p:Portfolio D o) (j:ℕ):Word:=
  if j≤p.fastest then media Configuration.file (snapshots D p.inputs j) else p.answer

theorem frameSize_mono (D:Decider) {N W U:ℕ} (n:N≤U) (w:W≤U):frameSize D N W≤frameSize D U U:=by
  unfold frameSize;gcongr

theorem Portfolio.state_size {D:Decider} {o:Fin D.k} (p:Portfolio D o) (j:ℕ):
    (p.state j).length≤resident D (p.source.length+p.workspace):=by
  let U:=p.source.length+p.workspace
  let M:=frameSize D U U
  have cap:frameSize D p.source.length p.workspace≤M:=frameSize_mono D (by dsimp only [U];omega) (by dsimp only [U];omega)
  have m:M≤resident D U:=by
    have h:2*M+1≤(U+1)*(2*M+1):=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change M≤(U+1)*(2*M+1);omega
  unfold Portfolio.state
  split
  · rename_i early
    have every:∀s∈snapshots D p.inputs j,s.file.length≤M:=by
      intro s hs;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs
      exact (p.frame_bound x hx j early).trans cap
    have bound:=MapFiles.media_bound Configuration.file (snapshots D p.inputs j) M every
    have counted:p.inputs.length≤p.source.length:=(MapFiles.media_inputs (id:Word→Word) p.inputs).1
    have count:p.inputs.length≤U:=counted.trans (Nat.le_add_right ..)
    have size:(snapshots D p.inputs j).length=p.inputs.length:=List.length_map ..
    rw [size] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le count))
  · exact p.answer_bound.trans (cap.trans m)

theorem Portfolio.state_start {D:Decider} {o:Fin D.k} (p:Portfolio D o):
    p.state 0=media Configuration.file (originals D p.inputs):=by
  rw [Portfolio.state,if_pos (Nat.zero_le _),snapshots_zero]

theorem Portfolio.state_end {D:Decider} {o:Fin D.k} (p:Portfolio D o):p.state (p.fastest+1)=p.answer:=
  if_neg (by omega)

theorem Portfolio.round_state {D:Decider} {o:Fin D.k} (p:Portfolio D o) (j:ℕ) (hj:j<p.fastest+1):
    round D o (snapshots D p.inputs j)=decide (j+1=p.fastest+1)::p.state (j+1):=by
  by_cases last:j=p.fastest
  · subst j
    rw [round_finish D o _ p.answer p.winner,p.state_end,decide_eq_true rfl]
  · have early:j<p.fastest:=by omega
    rw [round_continue D o _ (p.before j early),Portfolio.state,if_pos (by omega),snapshots_next,
      decide_eq_false (by omega)]

theorem ordinary (D:Decider) (o:Fin D.k):
    ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀p:Portfolio D o,
      let P:=A*(p.source.length+p.workspace+1)^e
      ∃t≤P*(p.fastest+1),FileCall.Returns R r (Fields.word p.source) (Fields.word p.answer) t P:=by
  obtain ⟨L,l,B,b,rounds⟩:=round_computed D o
  obtain ⟨Z,z,C,c,loop⟩:=Exchange.Controller.bounded L l
  obtain ⟨I,i,H,h,start⟩:=originals_computed D
  let M:=fun n=>resident D n
  let stepFee:=fun n=>B*(M n+2)^b
  let loopFee:=fun n=>C*(M n+1)^c
  let boot:=fun n=>H*(n+1)^h
  have budget:PolyBound (fun n=>boot n+1+loopFee n+116*(M n+1)+28*stepFee n+16*stepFee n):=by
    dsimp only [boot,loopFee,stepFee,M,resident,frameSize]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=budget
  refine ⟨call I i Z,Preparation.slot i z,A,e,?_⟩
  intro p
  let U:=p.source.length+p.workspace;let N:=p.fastest+1
  let Q:=M U;let S:=stepFee U;let V:=loopFee U;let B₀:=boot U;let P:=A*(U+1)^e
  have steps (j:ℕ) (hj:j<N):∃t≤S,FileCall.Returns L l (Fields.word (false::p.state j))
      (Fields.word (decide (j+1=N)::p.state (j+1))) t S:=by
    obtain ⟨t,ht,ret⟩:=rounds (snapshots D p.inputs j)
    simp only [] at ht ret
    have before:p.state j=media Configuration.file (snapshots D p.inputs j):=if_pos (by dsimp only [N] at hj;omega)
    have after_:=p.round_state j hj
    rw [←before] at ht ret
    rw [after_] at ret
    have cap:B*((false::p.state j).length+1)^b≤S:=Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by
        have size:(p.state j).length≤Q:=p.state_size j
        change (p.state j).length+1+1≤Q+2
        omega) _)
    exact ⟨t,ht.trans cap,space_mono ret cap⟩
  obtain ⟨t,ht,ret⟩:=loop N p.state Q S S (Nat.succ_pos _) (fun j _=>p.state_size j) steps
  rw [p.state_start,p.state_end] at ret
  obtain ⟨u,hu,prep⟩:=start p.inputs
  have source:(media (id:Word→Word) p.inputs).length=p.source.length:=rfl
  have bound:H*(p.source.length+1)^h≤B₀:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (by dsimp only [U];omega) h)
  rw [source] at hu prep
  have ready:=space_mono prep bound
  obtain ⟨v,hv,done⟩:=FileCall.executed I i Z z _ _ _ u t B₀ (V+16*S) ready ret
  have limits:B₀+1+V+116*(Q+1)+28*S+16*S≤P:=pay U
  have npos:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
  have fixed:B₀+1+V≤(B₀+1+V)*N:=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have all_:(B₀+1+V+116*(Q+1)+28*S)*N≤P*N:=Nat.mul_le_mul_right N (by omega)
  have clock:v≤P*N:=by
    change v≤u+1+t at hv
    change t≤V+N*(116*(Q+1)+28*S) at ht
    have init:u≤B₀:=hu.trans bound
    nlinarith [fixed,all_]
  exact ⟨v,clock,space_mono done (show max B₀ (V+16*S)≤P by omega)⟩

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.ordinary
