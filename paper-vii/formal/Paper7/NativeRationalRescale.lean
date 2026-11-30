import Paper7.NativeRationalPairBits
import Paper7.NativeEuclidPrepare
import Paper7.NativeBinaryGeometrySplit

namespace Paper7.NativeRationalRescale
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def result (w H:ℕ) (z:ℤ×ℕ):List Bool:=encode w (z.1:Word w)++BitStream.low (H+w) (z.2*2^H) []
def program (w H src dst:Term h):Family h:=
  .seq (copyTemplate w src dst)
    (.seq (zeroTemplate H (dst.plus w))
      (copyTemplate w (src.plus w) ((dst.plus w).plus H)))

theorem low_shift (H w b:ℕ):
    BitStream.low (H+w) (b*2^H) []=BitStream.low H 0 []++BitStream.low w b []:=by
  rw [NativeBinaryGeometrySplit.low_split,Nat.mul_div_left _ (Nat.two_pow_pos H)]
  rw [←low_mod H (b*2^H),Nat.mul_mod_left]

theorem computed (w H src dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℤ×ℕ)
    (fit:src.eval v+2*w.eval v≤dst.eval v)
    (raw:view m (src.eval v) (2*w.eval v)=NativeRational.pairBits (w.eval v) z):
    let out:=rows 0 m ((program w H src dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      view out (dst.eval v) (w.eval v+(H.eval v+w.eval v))=result (w.eval v) (H.eval v) z:=by
  let one:=rows 0 m (copyRows (w.eval v) (src.eval v) (dst.eval v))
  let two:=rows 0 one (zeroRows (H.eval v) (dst.eval v+w.eval v))
  let three:=rows 0 two (copyRows (w.eval v) (src.eval v+w.eval v) (dst.eval v+w.eval v+H.eval v))
  have fields:=NativeRational.pairBits_split m (src.eval v) (w.eval v) z raw
  have first:view one (dst.eval v) (w.eval v)=encode (w.eval v) (z.1:Word (w.eval v)):=
    (copy_value _ _ _ m (Or.inl (by omega))).trans fields.1
  have den1:view one (src.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) z.2 []:=
    (NativeEuclidRound.copied_else _ _ _ _ _ m (Or.inl (by omega))).trans fields.2
  have num2:view two (dst.eval v) (w.eval v)=encode (w.eval v) (z.1:Word (w.eval v)):=
    (NativeEuclidRound.zero_else _ _ _ _ one (Or.inl le_rfl)).trans first
  have den2:view two (src.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) z.2 []:=
    (NativeEuclidRound.zero_else _ _ _ _ one (Or.inl (by omega))).trans den1
  have zero2:view two (dst.eval v+w.eval v) (H.eval v)=BitStream.low (H.eval v) 0 []:=zero_value _ _ one
  have num3:view three (dst.eval v) (w.eval v)=encode (w.eval v) (z.1:Word (w.eval v)):=
    (NativeEuclidRound.copied_else _ _ _ _ _ two (Or.inl (by omega))).trans num2
  have zero3:view three (dst.eval v+w.eval v) (H.eval v)=BitStream.low (H.eval v) 0 []:=
    (NativeEuclidRound.copied_else _ _ _ _ _ two (Or.inl le_rfl)).trans zero2
  have den3:view three (dst.eval v+w.eval v+H.eval v) (w.eval v)=BitStream.low (w.eval v) z.2 []:=
    (copy_value _ _ _ two (Or.inl (by omega))).trans den2
  simp only [program,Family.rows,rows_append,copy_template,zero_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · intro i hi
    exact (copy_other _ _ _ _ two (Or.inl (by omega))).trans
      ((map_old _ _ _ _ _ one i (by omega)).trans (copy_other _ _ _ _ m (Or.inl hi)))
  · change view three _ _=_
    rw [view_append,view_append,num3,zero3,den3,result,low_shift]

theorem value (z:ℤ×ℕ) (H:ℕ):
    (z.1:ℚ)/(z.2*2^H:ℕ)=((z.1:ℚ)/z.2)/(2^H:ℕ):=by
  rw [Nat.cast_mul,div_div]

end Paper7.NativeRationalRescale
#print axioms Paper7.NativeRationalRescale.computed
