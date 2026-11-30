import Paper7.NormalBarrierQuotientMachineComposition
import Paper7.NormalBarrierQuotientParallelFiles

/-! Attach a short computed field before an exponentially long physical
file in linear overhead in its actual length. Both runs start at the
same ordinary input and the final two formatted tapes are assembled
on a single real output lane. -/
namespace Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem attach {α : Type} {s a b : α→Word} {q : α→ℕ}
    (pos : ∀x,0<q x) (left : Computes s a) (right : Runs s b q q) :
    Runs s (fun x=>Files.pair (a x) (b x)) q q := by
  obtain ⟨U,u,A,e,l⟩:=left;obtain ⟨D,o,B,f,r⟩:=right
  have price : PolyBound (fun n=>10*n+14+6*(A*(n+1)^e)+3*(B*(n+1)^f)) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,bill⟩:=price
  refine ⟨ParallelFiles.device U u D o,ParallelFiles.port U u D o,C,c,?_⟩;intro x
  let n:=(s x).length
  let L:=A*(n+1)^e
  let R:=B*(n+1)^f
  let P:=C*(n+1)^c
  obtain ⟨t,ct,first⟩:=l x;obtain ⟨v,cv,second⟩:=r x
  obtain ⟨z,cz,both⟩:=ParallelFiles.both U u D o _ _ _ t v _ _ first second
  have ol := returned_length first
  have or_ := returned_length second
  change (a x).length≤n+t at ol;change (b x).length≤n+v at or_
  change t≤L at ct;change v≤q x*R at cv
  let extra:=10*n+14+6*L
  have raw : 3*(Fields.word (s x)).1+8+t+v+PairMedia.fee (Fields.word (a x)).1 (Fields.word (b x)).1 ≤ q x*P := calc
    _ ≤ extra+3*(q x*R) := by
      change 3*n+8+t+v+(5*(a x).length+2*(b x).length+6)≤_;dsimp only [extra];omega
    _ ≤ q x*extra+3*(q x*R) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (pos x)) _
    _ = q x*(10*n+14+6*L+3*R) := by dsimp only [extra];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (bill n)
  simp only [Fields.bits_word] at both
  exact ⟨z,cz.trans raw,space_mono both raw⟩

theorem larger {α : Type} {s y : α→Word} {f w T W : α→ℕ}
    (run_ : Runs s y f w) (clock : ∀x,f x≤T x) (space : ∀x,w x≤W x) : Runs s y T W := by
  obtain ⟨D,o,A,e,go⟩:=run_;refine ⟨D,o,A,e,?_⟩;intro x;obtain ⟨t,ct,ok⟩:=go x
  exact ⟨t,ct.trans (Nat.mul_le_mul_right _ (clock x)),space_mono ok (Nat.mul_le_mul_right _ (space x))⟩

end Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
#print axioms Paper7.NormalBarrier.QuotientRecovery.ScaledRounds.attach

