import Paper7.CircuitOracleRelativeClasses
import Paper7.CircuitLanguageDecoderNP

namespace Paper7.CircuitLanguages.Relativized.Complexity.Decoded
open WordSimulation.MultiTape ReductionLanguages Preparation Counter
open Preparation.Decoder

def verify (U : Reader) (c p : ℕ) (V : Complexity.Verifier A):=Handoff.call (prepare U c p) (preparedPort U c p) V.device
def totalDevice (U : Reader) (c p : ℕ) (V : Complexity.Verifier A):=Handoff.call (warm Normalizer.program) (port 1) (verify U c p V)
def verFee (U : Reader) (c p a d N : ℕ):=prepPrice U c p N+1+a*(fileSize c p (U.room N)+1)^d
def totalFee (U : Reader) (c p a d N : ℕ):=(4*N+5+(2*N+1)+4)+1+verFee U c p a d (2*N+1)
theorem verified (U : Reader) (c p : ℕ) (V : Complexity.Verifier A) (q y : Word) (N : ℕ) (small : (Tagged.pairWord q y).length≤N):
    let x:=Fields.word (Tagged.pairWord q y);let M:=verify U c p V
    ∃t≤verFee U c p V.coefficient V.degree N,let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ (M.readout C=true ↔ Accept A V.device (Fields.word (result c p (U.word q) y))):=by
  let x:=Fields.word (Tagged.pairWord q y)
  let a:=U.word q
  let z:=result c p a y
  obtain ⟨t,lt,prepared,head,file⟩:=prep_run U c p q y N small
  obtain ⟨u,lu,done,ok⟩:=accepted V (Fields.word z)
  obtain ⟨s,ls,halt,correct⟩:=Handoff.called (prepare U c p) (preparedPort U c p) V.device A x (Fields.word z) t u prepared head file done
  have qn:q.length≤N:=by simp [Tagged.pairWord,Fields.unary] at small;omega
  have smallA:a.length≤U.room N:=(U.word_le q).trans (U.room_mono qn)
  have bytes:(Fields.word z).1≤fileSize c p (U.room N):=by
    change (result c p a y).length≤_
    rw [result_length];unfold fileSize count;gcongr
  have price:=lu.trans (Nat.mul_le_mul_left V.coefficient (Nat.pow_le_pow_left (Nat.add_le_add_right bytes 1) V.degree))
  exact ⟨s,ls.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) price),halt,(congrArg (fun b:Bool=>b=true) correct).to_iff.trans ok⟩

theorem actual (U : Reader) (c p : ℕ) (V : Complexity.Verifier A) (x : Input) (q y : Word)
    (eq : Normalizer.norm (Fields.bits x)=Tagged.pairWord q y):
    let M:=totalDevice U c p V
    ∃t≤totalFee U c p V.coefficient V.degree x.1,let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ (M.readout C=true ↔ Accept A V.device (Fields.word (result c p (U.word q) y))):=by
  obtain ⟨s,path,bytes⟩:=Normalizer.printed x (fun _=>false)
  obtain ⟨t,lt,start,head,copy⟩:=warmed path
  rw [bytes,eq] at copy
  have len:(Normalizer.norm (Fields.bits x)).length=2*x.1+1:=by simp [Normalizer.norm,Fields.bits];omega
  rw [bytes,len] at lt
  obtain ⟨u,lu,done,ok⟩:=verified U c p V q y (2*x.1+1) (eq ▸ len.le)
  obtain ⟨v,lv,halt,answer⟩:=Handoff.called (warm Normalizer.program) (port 1) (verify U c p V) A x
    (Fields.word (Tagged.pairWord q y)) t u start head copy done
  exact ⟨v,lv.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) lu),halt,(congrArg (fun b:Bool=>b=true) answer).to_iff.trans ok⟩

end Paper7.CircuitLanguages.Relativized.Complexity.Decoded
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Decoded.actual
