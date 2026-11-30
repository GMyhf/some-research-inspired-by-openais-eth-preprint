import Paper7.NativeWordRightShift
import Paper7.NativeRationalHalving
import Paper7.NativeEuclidRound
import Paper7.NativeBinaryMux

namespace Paper7.NativeRationalHalving
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def bits (w:ℕ) (z:ℕ×ℕ):List Bool:=BitStream.low w z.1 []++BitStream.low w z.2 []

theorem split_bits (m:ℤ→Bool) (a w:ℕ) (z:ℕ×ℕ) (raw:view m a (2*w)=bits w z):
    view m a w=BitStream.low w z.1 [] ∧ view m (a+w) w=BitStream.low w z.2 []:=by
  have h:=view_split m a (BitStream.low w z.1 []) (BitStream.low w z.2 []) (by
    simpa only [BitStream.low_length,List.length_nil,Nat.add_zero,List.length_append,←two_mul] using raw)
  simpa only [BitStream.low_length,List.length_nil,Nat.add_zero] using h

def size (w:Term h):Term h:=(.constant 2:Term h).times w
def muxAt (w d:Term h):Term h:=d.plus (size w)
def selectedAt (w d:Term h):Term h:=(muxAt w d).plus ((.constant 2:Term h).times (size w))
def stage (w a d:Term h):Family h:=
  .seq (NativeWordRightShift.program w a d)
    (.seq (NativeWordRightShift.program w (a.plus w) (d.plus w))
      (.seq (muxTemplate (size w) a d a (muxAt w d))
        (copyTemplate (size w) (selectedAt w d) a)))

theorem stage_value (w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℕ×ℕ)
    (positive:0<w.eval v) (first:z.1<2^w.eval v) (second:z.2<2^w.eval v)
    (fit:a.eval v+2*w.eval v≤d.eval v)
    (raw:view m (a.eval v) (2*w.eval v)=bits (w.eval v) z):
    let out:=rows 0 m ((stage w a d).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (2*w.eval v)=bits (w.eval v) (step z):=by
  have sv:(size w).eval v=2*w.eval v:=by simp only [size,Term.times_value,Term.eval]
  have mv:(muxAt w d).eval v=d.eval v+2*w.eval v:=by simp only [muxAt,Term.plus,Term.eval,Bin.eval,sv]
  have ov:(selectedAt w d).eval v=(muxAt w d).eval v+2*(2*w.eval v):=by
    simp only [selectedAt,Term.plus,Term.eval,Bin.eval,Term.times_value,sv]
  let one:=rows 0 m ((NativeWordRightShift.program w a d).rows v)
  let two:=rows 0 one ((NativeWordRightShift.program w (a.plus w) (d.plus w)).rows v)
  let three:=rows 0 two (muxRows (2*w.eval v) (a.eval v) (d.eval v) (a.eval v) ((muxAt w d).eval v))
  have input:=split_bits m (a.eval v) (w.eval v) z raw
  have shift1:=NativeWordRightShift.shifted w a d v m z.1 first (by omega) input.1
  have second1:view one (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) z.2 []:=
    (below_view m one (d.eval v) _ _ shift1.1 (by omega)).trans input.2
  have shift2:=NativeWordRightShift.shifted w (a.plus w) (d.plus w) v one z.2 second
    (by change a.eval v+w.eval v+w.eval v≤d.eval v+w.eval v;omega) second1
  have first2:view two (d.eval v) (w.eval v)=BitStream.low (w.eval v) (z.1/2) []:=
    (below_view one two (d.eval v+w.eval v) _ _ shift2.1 le_rfl).trans shift1.2
  have old:∀i:ℕ,i<d.eval v → two i=m i:=fun i hi=>(shift2.1 i (by change i<d.eval v+w.eval v;omega)).trans (shift1.1 i hi)
  have input2:view two (a.eval v) (2*w.eval v)=bits (w.eval v) z:=
    (below_view m two (d.eval v) _ _ old fit).trans raw
  have second2:view two (d.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (z.2/2) []:=shift2.2
  have halves:view two (d.eval v) (2*w.eval v)=bits (w.eval v) (z.1/2,z.2/2):=by
    rw [two_mul,view_append,first2,second2]
    rfl
  have flag2:two (a.eval v)=z.1.testBit 0:=by
    have at0:=(low_at ..).mp input.1 ⟨0,positive⟩
    simpa only [Nat.add_zero] using (old (a.eval v) (by omega)).trans at0
  have selected:view three ((selectedAt w d).eval v) (2*w.eval v)=bits (w.eval v) (step z):=by
    rw [ov]
    have h:=mux_value (2*w.eval v) (a.eval v) (d.eval v) (a.eval v) ((muxAt w d).eval v) two
      (by omega) (by omega) (by omega)
    rw [input2,halves,flag2] at h
    cases bit:z.1.testBit 0 <;>simpa only [step,bit,Bool.false_eq_true,if_false,if_true] using h
  have before:∀i:ℕ,i<a.eval v → three i=m i:=fun i hi=>
    (mux_old _ _ _ _ _ two i (by omega)).trans (old i (by omega))
  simp only [stage,Family.rows,rows_append,mux_template,copy_template,sv]
  exact ⟨fun i hi=>(copy_other _ _ _ _ three (Or.inl hi)).trans (before i hi),
    (copy_value _ _ _ three (Or.inr (by omega))).trans selected⟩

end Paper7.NativeRationalHalving
#print axioms Paper7.NativeRationalHalving.stage_value
