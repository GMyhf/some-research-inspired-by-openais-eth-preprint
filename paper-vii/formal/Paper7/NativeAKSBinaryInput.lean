import Paper7.NativeAKSPrimalityGuard
import Paper7.NativeBinaryReverse
import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeEuclidRound

namespace Paper7.NativeAKSBinaryInput
open NativeAKS NativeBinary NativeAKSMachine WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def tailAt (L:Term h):Term h:=L.plus L
def outputT (L:Term h):Term h:=L.plus (widthT L)
def prepare (L:Term h):Family h:=
  .seq (NativeBinaryReverse.code L (.constant 0) L) (zeroTemplate ((widthT L).minus L) (tailAt L))
def program (L:Term h):Family h:=
  .seq (prepare L) (NativeAKSPrimalityGuard.program L L (.constant 0) (outputT L))

theorem prepared (L:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ) (size:N<2^L.eval v)
    (raw:view m 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((prepare L).rows v)
    (∀i:ℕ,i<L.eval v → out i=m i) ∧
      view out (L.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=by
  have tv:(tailAt L).eval v=L.eval v+L.eval v:=rfl
  have wide:L.eval v≤(widthT L).eval v:=(width_bounds L v).2.1
  let first:=rows 0 m ((NativeBinaryReverse.code L (.constant 0) L).rows v)
  let out:=rows 0 first (zeroRows ((widthT L).eval v-L.eval v) ((tailAt L).eval v))
  have reverse:=NativeBinaryReverse.reversed L (Term.constant 0) L v m (by change 0+L.eval v≤L.eval v;omega)
  change view first (L.eval v) (L.eval v)=(view m 0 (L.eval v)).reverse ∧
    (∀i:ℕ,i<L.eval v → first i=m i) at reverse
  rw [raw,List.reverse_reverse] at reverse
  have old:∀i:ℕ,i<(tailAt L).eval v → out i=first i:=map_old _ _ _ _ _ first
  have head:view out (L.eval v) (L.eval v)=BitStream.low (L.eval v) N []:=
    (below_view first out ((tailAt L).eval v) _ _ old (by rw [tv])).trans reverse.1
  have tail:view out (L.eval v+L.eval v) ((widthT L).eval v-L.eval v)=
      BitStream.low ((widthT L).eval v-L.eval v) 0 []:=zero_value _ _ first
  have full:view out (L.eval v) (L.eval v+((widthT L).eval v-L.eval v))=
      BitStream.low (L.eval v+((widthT L).eval v-L.eval v)) N []:=by
    rw [view_append,head,tail,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt size]
  rw [Nat.add_sub_of_le wide] at full
  simp only [prepare,Family.rows,rows_append,zero_template,Term.minus,Term.eval,Bin.eval]
  exact ⟨fun i hi=>(old i (by omega)).trans (reverse.2 i hi),full⟩

theorem checked (L:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ) (size:N<2^L.eval v)
    (raw:view m 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L).rows v)
    (∀i:ℕ,i<L.eval v → out i=m i) ∧ out ((outputT L).eval v)=decide N.Prime:=by
  have ov:(outputT L).eval v=L.eval v+(widthT L).eval v:=rfl
  let start:=rows 0 m ((prepare L).rows v)
  have input:=prepared L v m N size raw
  have exponent:view start 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse:=
    (below_view m start (L.eval v) _ _ input.1 (by omega)).trans raw
  have run_:=NativeAKSPrimalityGuard.checked L L (Term.constant 0) (outputT L) v start N size
    (by rw [ov]) (by change 0+L.eval v≤_;omega) input.2 exponent
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i (by omega)).trans (input.1 i hi),run_.2⟩

end Paper7.NativeAKSBinaryInput
#print axioms Paper7.NativeAKSBinaryInput.checked
