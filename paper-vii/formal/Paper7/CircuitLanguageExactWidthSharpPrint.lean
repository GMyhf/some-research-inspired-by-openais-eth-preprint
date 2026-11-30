import Paper7.CircuitLanguageExactWidthSharpStart
import Paper7.CircuitLanguageExactWidthSharpRound
import Paper7.CircuitLanguageExactWidthEnumeratePrinter

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape CircuitEncoding ReductionLanguages

def history (xs : Word) (w n : ℕ):=Scratch.Map.records ((List.range n).map (Exhaust.query xs w))
def cycleFee (n w : ℕ):=roundFee n w+(w+1)
def recordLength (n w : ℕ):=2*(2*n+1+w)+1

theorem added (xs : Word) (w j : ℕ):history xs w (j+1)=history xs w j++Scratch.Map.record (Exhaust.query xs w j):=by
  simp only [history,List.range_succ,List.map_append,List.map_cons,List.map_nil,Scratch.Map.records,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem length_history (xs : Word) (w j : ℕ):(history xs w j).length=j*recordLength xs.length w:=by
  induction j with
  | zero=>rw [Nat.zero_mul];rfl
  | succ j ih=>
    rw [added,List.length_append,ih,Nat.succ_mul]
    simp only [Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton,Exhaust.query,Counter.Tagged.pairWord,
      Fields.unary,List.length_replicate,Code.field_length,recordLength];omega

theorem rounds (xs : Word) (w j : ℕ) (small:j<2^w):
    Travel xs (at_ measure 0 0 (Code.field w 0) [])
      (at_ measure 0 0 (Code.field w j) (history xs w j)) (j*cycleFee xs.length w):=by
  induction j with
  | zero=>rw [Nat.zero_mul];rfl
  | succ j ih=>
    have prior:=ih (by omega)
    have fresh_:=round xs (Code.field w j) (history xs w j)
    rw [Code.field_length,show pairWord xs (Code.field w j)=Exhaust.query xs w j from rfl,←added] at fresh_
    have advance:=carry_next xs (history xs w (j+1)) w j small
    rw [Nat.succ_mul]
    exact together prior (together fresh_ advance)

def port:Fin device.k:=(2:Fin 3)
def work (n w : ℕ):=3*w+4+2^w*(10*n+5*w+10)

theorem printed (w : ℕ) (tail : Word):
    let xs:=Fields.unary w++tail;let media:=Scratch.Map.records (Exhaust.questions xs w)
    Decoder.At device port (Fields.word xs) (Fields.word media) (work xs.length w):=by
  let xs:=Fields.unary w++tail;let E:=2^w;let media:=history xs w E
  have pos:0<E:=Nat.two_pow_pos _
  have first:=started w tail
  have body:=rounds xs w (E-1) (by change E-1<E;omega)
  have last_:=round xs (Code.field w (E-1)) (history xs w (E-1))
  rw [Code.field_length,show pairWord xs (Code.field w (E-1))=Exhaust.query xs w (E-1) from rfl,←added,
    show E-1+1=E by omega] at last_
  have overflow:=carry_end xs media w
  have end_:=returned xs (List.replicate w false) media 0 (-1) media.length le_rfl
  have all_:=together first (together body (together last_ (together overflow end_)))
  let t:=3*w+3+((E-1)*cycleFee xs.length w+(roundFee xs.length w+(w+1+(media.length+1))))
  have actual:run device.machine (device.initial (Fields.word xs)) t=physical xs ⟨done,0,-1,0,List.replicate w false,media⟩:=by
    rw [initial_exact];exact all_
  have size_:media.length=E*recordLength xs.length w:=length_history ..
  have tally:(E-1)*cycleFee xs.length w+cycleFee xs.length w=E*cycleFee xs.length w:=by
    rw [←Nat.succ_mul,show (E-1).succ=E by omega]
  have clock:t=work xs.length w:=by
    dsimp only [t];rw [size_]
    change _=3*w+4+E*(10*xs.length+5*w+10)
    have p:cycleFee xs.length w+recordLength xs.length w=10*xs.length+5*w+10:=by unfold cycleFee roundFee recordLength;omega
    rw [←p,Nat.mul_add];unfold cycleFee at tally ⊢;omega
  refine ⟨t,clock.le,?_,?_,?_⟩
  · rw [actual];exact stopped xs _ rfl
  · rw [actual];rfl
  · intro z b;rw [actual];exact canonical media z b

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.printed

