import Paper7.QuantumDyadicNumerators
import Paper7.QuantumFairWords
import Paper7.NativeBinaryFieldNumber
import Paper7.NativeBinaryReverse
import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeRadixBias

/-! The dyadic place and index are formed from the actual chronological
coin field. The source supplies the t coin bits, never a unary index
or a register preloaded with the (potentially exponential) place. -/
namespace Paper7.QuantumTrialProgram
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation
def pad (w t d:Term k):Family k:=zeroTemplate (w.minus t) (d.plus t)
theorem padded (w t d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ)
    (fits:t.eval v≤w.eval v) (small:x<2^t.eval v) (input_:view m (d.eval v) (t.eval v)=BitStream.low (t.eval v) x []):
    let out:=rows 0 m ((pad w t d).rows v)
    (∀j:ℕ,j<d.eval v→ out j=m j) ∧ view out (d.eval v) (w.eval v)=BitStream.low (w.eval v) x []:=by
  let W:=w.eval v;let T:=t.eval v;let D:=d.eval v
  let out:=rows 0 m (zeroRows (W-T) (D+T))
  have old:∀j:ℕ,j<D+T→ out j=m j:=map_old _ _ _ _ _ m
  have head:view out D T=BitStream.low T x []:=(below_view m out _ _ _ old le_rfl).trans input_
  have tail:view out (D+T) (W-T)=BitStream.low (W-T) 0 []:=zero_value .. 
  have full:view out D (T+(W-T))=BitStream.low (T+(W-T)) x []:=by
    rw [view_append,head,tail,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt small]
  rw [Nat.add_sub_of_le fits] at full
  simp only [pad,zero_template,Term.minus,Term.plus,Term.eval,Bin.eval]
  exact ⟨fun j hj=>old j (by omega),full⟩
def digitsProgram (w t src d:Term k):Family k:=.seq (NativeBinaryReverse.code t src d) (pad w t d)
theorem digits_ (w t src d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (fit:src.eval v+t.eval v≤d.eval v) (wide:t.eval v≤w.eval v):
    let j:=ResidueSlices.number m (src.eval v) (t.eval v);let out:=rows 0 m ((digitsProgram w t src d).rows v)
    (∀i:ℕ,i<d.eval v→ out i=m i) ∧ view out (d.eval v) (w.eval v)=encode (w.eval v) (j:Word (w.eval v)):=by
  let j:=ResidueSlices.number m (src.eval v) (t.eval v)
  let m1:=rows 0 m ((NativeBinaryReverse.code t src d).rows v)
  have old:=NativeBinaryReverse.reversed t src d v m fit
  have repr:view m1 (d.eval v) (t.eval v)=BitStream.low (t.eval v) j []:=by
    rw [old.1,NativeBinaryFieldNumber.canonical,List.reverse_reverse]
  have val:=padded w t d v m1 j wide (FiniteThreshold.number_lt _) repr
  simp only [digitsProgram,Family.rows,rows_append,encode_cast]
  exact ⟨fun i hi=>(val.1 i hi).trans (old.2 i hi),val.2⟩
def placeProgram (w t d:Term k):Family k:=.seq (NativeSignedRadix.powerWord t d) (pad w (t.plus (.constant 1)) d)
theorem place_ (w t d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (wide:t.eval v+1≤w.eval v):
    let out:=rows 0 m ((placeProgram w t d).rows v)
    (∀i:ℕ,i<d.eval v→ out i=m i) ∧ view out (d.eval v) (w.eval v)=encode (w.eval v) ((2^t.eval v:ℕ):Word (w.eval v)):=by
  let m1:=rows 0 m ((NativeSignedRadix.powerWord t d).rows v)
  have power:=NativeSignedRadix.power_written t d v m
  have small:2^t.eval v<2^(t.eval v+1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have val:=padded w (t.plus (.constant 1)) d v m1 (2^t.eval v) wide small power.1
  simp only [placeProgram,Family.rows,rows_append,encode_cast]
  exact ⟨fun i hi=>(val.1 i hi).trans (power.2 i hi),val.2⟩
#print axioms digits_
#print axioms place_
end Paper7.QuantumTrialProgram
