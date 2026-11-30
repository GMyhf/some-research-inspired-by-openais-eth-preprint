import Paper7.CircuitBlocksD2EnvelopeReturn
import Paper7.CircuitReductionPolynomialGoal

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
open CircuitBlocks.Boundary CircuitBlocks.Boundary.Monomial.Batch NativeBinary NativePhysicalSlots.Stream
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open ReductionLanguages Emit

def size (A N:ℕ):ℕ:=(A+2)*(N+1)
def widen (A:ℕ) (N R:Term k):Term k:=(Term.constant (A+2)).times ((N.minus (afterPair R)).plus (.constant 1))
def shell (A:ℕ) (N:Term k):Plan k:=bindUnary N (.constant 0)
  (.seq (marks (widen A N.up index)) (interval (succT index) index))
def allowance (A:ℕ) (N:Term k):Term k:=((Term.constant (A+2)).times (N.plus (.constant 1))).plus (.constant 1)

theorem envelope_size (A N:ℕ):N+1≤size A N:=by exact Nat.le_mul_of_pos_left _ (by omega)
theorem marks_spelling (A:ℕ) (ys xs:List Bool):
    let raw:=Tagged.pairWord ys xs;let N:=raw.length
    text_ (size A N+1) (memory raw) (N+N+1) (shell A incoming) (fun _=>N)=
      Fields.unary (size A xs.length)++ys:=by
  let raw:=Tagged.pairWord ys xs;let N:=raw.length;let R:=ys.length;let U:=size A N+1;let z:=fun _:Fin 1=>N;let h:=extend z R
  have full:N=R+1+(R+xs.length):=by simp only [N,R,raw,Tagged.pairWord,List.length_append,ResidueSegments.unary_length]
  have room:=envelope_size A N
  have len:=view_split (memory raw) 0 (Fields.unary R) (ys++xs) (memory_view raw)
  rw [ResidueSegments.unary_length,Nat.zero_add] at len
  have data_:=(view_split (memory raw) (R+1) ys xs len.2).1
  have read_:=unary_bind incoming (.constant 0) (.seq (marks (widen A incoming.up index)) (interval (succT index) index)) z (memory raw)
    (N+N+1) U R len.1 (by change R≤N;omega) (by change N+1≤size A N+1;omega) (by change 0+N<N+N+1;omega)
  have param:(widen A incoming.up index).eval h=size A xs.length:=by
    rw [widen,Term.times_value];change (A+2)*(incoming.up.eval h-(afterPair index).eval h+1)=_
    rw [Term.lifted];change (A+2)*(N-(index.eval h+index.eval h+1)+1)=_
    rw [index_value];unfold size;congr 2;omega
  have small:size A xs.length≤U:=by
    have le:=Nat.mul_le_mul_left (A+2) (show xs.length+1≤N+1 by omega)
    change (A+2)*(xs.length+1)≤(A+2)*(N+1)+1;omega
  have src:(succT (index:Term 2)).eval h=R+1:=congrArg (·+1) (index_value z R)
  have got:=interval_ (succT index) index U h (memory raw) (N+N+1)
    (by rw [index_value];dsimp only [U];omega) (by rw [src,index_value];omega)
  rw [src,index_value,data_] at got
  exact read_.trans (by rw [text_,marks_value _ _ _ _ _ (param ▸ small),param,got])

theorem header_file (A:ℕ):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D o f (fun N=>C*(N+1)^d) ∧
    ∀xs ys:List Bool,f (Fields.word (Tagged.pairWord ys xs))=Fields.word (Fields.unary (size A xs.length)++ys):=by
  obtain ⟨D,a,f,C,e,run_,write⟩:=plain_plan .empty (shell A incoming) (allowance A incoming) (readCap incoming)
  refine ⟨D,a,f,C,e,run_,?_⟩;intro xs ys
  let raw:=Tagged.pairWord ys xs;let N:=raw.length;let z:=fun _:Fin 1=>N
  have cost:(allowance A incoming).eval z=size A N+1:=by change ((Term.constant (A+2)).times (incoming.plus (.constant 1))).eval z+1=_;rw [Term.times_value];rfl
  have bytes:=write (Fields.word raw) (show 0<(allowance A incoming).eval z by rw [cost];omega)
  rw [Fields.bits_word] at bytes
  change Fields.bits (f (Fields.word raw))=text_ ((allowance A incoming).eval z) (memory raw) (N+N+1) (shell A incoming) z at bytes
  rw [cost] at bytes
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (bytes.trans (marks_spelling A ys xs)))

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding.header_file

