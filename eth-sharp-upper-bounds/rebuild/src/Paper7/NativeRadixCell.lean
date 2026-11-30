import Paper7.NativeRadixWord
import Paper7.AlgebraPermissionTransferSignedResize

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision

def resizeAt (k d:Term h):Term h:=((d.plus (k.plus (.constant 1))).plus (k.plus (.constant 1))).plus (.constant 4)
def cellResult (k w d:Term h):Term h:=PermissionTransferSignedResize.outputT (k.plus (.constant 1)) w (resizeAt k d)
def cell (k w a half dst d:Term h):Family h:=
  .seq (subTemplate (k.plus (.constant 1)) a half d ((d.plus (k.plus (.constant 1))).plus (k.plus (.constant 1))))
    (.seq (PermissionTransferSignedResize.emit k w (d.plus (k.plus (.constant 1))) (resizeAt k d))
      (copyTemplate w (cellResult k w d) dst))

theorem cell_written (k w a half dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:ℤ)
    (bound:x.natAbs<2^k.eval v)
    (af:a.eval v+(k.eval v+1)≤dst.eval v) (hf:half.eval v+(k.eval v+1)≤dst.eval v)
    (space:dst.eval v+w.eval v≤d.eval v)
    (ab:view m (a.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (offset (k.eval v) x) [])
    (hb:view m (half.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) []):
    let out:=rows 0 m ((cell k w a half dst d).rows v)
    view out (dst.eval v) (w.eval v)=encode (w.eval v) (x:Word (w.eval v)) ∧
      ∀j:ℕ,j<dst.eval v → out j=m j:=by
  let b:=k.eval v+1
  let D:=d.eval v
  let R:=(resizeAt k d).eval v
  let now:=rows 0 m (subRows b (a.eval v) (half.eval v) D (D+b+b))
  let next:=rows 0 now (PermissionTransferSignedResize.code_ (k.eval v) (w.eval v) (D+b) R)
  have rd:R=D+b+b+4:=rfl
  have dd:dst.eval v≤D:=by omega
  have sub_:=word_sub b (a.eval v) (half.eval v) D (D+b+b) m
    (offset (k.eval v) x:Word b) ((2^k.eval v:ℕ):Word b) (af.trans dd) (hf.trans dd) (by omega)
    (ab.trans (encode_cast _ _).symm) (hb.trans (encode_cast _ _).symm)
  have eq_:(offset (k.eval v) x:Word b)-((2^k.eval v:ℕ):Word b)=(x:Word b):=by
    have h:=(offset_exact (k.eval v) x bound).1
    have casted:=congrArg (fun z:ℤ=>(z:Word b)) h
    simp only [Int.cast_natCast,Int.cast_add] at casted
    rw [casted,add_sub_cancel_right]
  rw [eq_] at sub_
  have old:∀j:ℕ,j<D → now j=m j:=sub_old _ _ _ _ _ m (af.trans dd) (by omega)
  have resize:=PermissionTransferSignedResize.value (k.eval v) (w.eval v) (D+b) R now x bound (by omega) sub_
  have output:(cellResult k w d).eval v=PermissionTransferSignedResize.output b (w.eval v) R:=by
    rw [cellResult,PermissionTransferSignedResize.out_eval]
    rfl
  have gap:D≤PermissionTransferSignedResize.output b (w.eval v) R:=by
    simp only [PermissionTransferSignedResize.output,PermissionTransferSignedResize.center,
      PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
    omega
  have copy_:=copy_value (w.eval v) (PermissionTransferSignedResize.output b (w.eval v) R) (dst.eval v) next
    (Or.inr (space.trans gap))
  simp only [cell,Family.rows,rows_append,sub_template,PermissionTransferSignedResize.printed,copy_template,
    Term.plus,Term.eval,Bin.eval,output]
  refine ⟨copy_.trans resize.2,?_⟩
  intro j hj
  exact (copy_other _ _ _ j next (Or.inl hj)).trans ((resize.1 j (by omega)).trans (old j (hj.trans_le dd)))

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.cell_written
