import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeBinaryCopy

/-! Extend an original most-significant-bit field by explicitly
writing zero high digits and copying its unchanged source digits. -/
namespace Paper7.NativeBinaryZeroExtend
open NativeBinary NativeBinaryGeometrySplit WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code (h extra source dest:Term k):Family k:=
  .seq (zeroTemplate extra dest) (copyTemplate h source (dest.plus extra))

theorem value (h extra source dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ)
    (bound:x<2^(h.eval v)) (fit:source.eval v+h.eval v≤dest.eval v)
    (input:view m (source.eval v) (h.eval v)=(BitStream.low (h.eval v) x []).reverse):
    let out:=rows 0 m ((code h extra source dest).rows v)
    (∀j:ℕ,(j<dest.eval v ∨ dest.eval v+extra.eval v+h.eval v≤j) → out j=m j) ∧
      view out (dest.eval v) (extra.eval v+h.eval v)=
        (BitStream.low (extra.eval v+h.eval v) x []).reverse:=by
  let mid:=rows 0 m (zeroRows (extra.eval v) (dest.eval v))
  have input_:view mid (source.eval v) (h.eval v)=(BitStream.low (h.eval v) x []).reverse:=by
    apply Eq.trans ?_ input
    apply view_congr;intro j hj
    exact map_old _ _ _ _ _ _ _ (by omega)
  have copied:=(copy_value (h.eval v) (source.eval v) (dest.eval v+extra.eval v) mid (Or.inl (by omega))).trans input_
  have zero_:view (rows 0 mid (copyRows (h.eval v) (source.eval v) (dest.eval v+extra.eval v)))
      (dest.eval v) (extra.eval v)=List.replicate (extra.eval v) false:=by
    apply Eq.trans (b:=view mid (dest.eval v) (extra.eval v)) ?_ (by rw [zero_value,low_zero])
    apply view_congr;intro j hj
    exact copy_other _ _ _ _ mid (Or.inl (by omega))
  dsimp only
  simp only [code,Family.rows,rows_append,zero_template,copy_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · intro j away
    exact (copy_other _ _ _ j mid (by omega)).trans (map_outside _ _ _ _ _ m j (by omega))
  · rw [view_append,zero_,copied]
    have padded:=padded_zero_extension (h.eval v) (extra.eval v) x bound
    rw [Nat.add_comm (h.eval v) (extra.eval v)] at padded
    exact padded.symm

#print axioms value
end Paper7.NativeBinaryZeroExtend
