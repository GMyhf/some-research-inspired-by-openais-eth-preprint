import Paper7.NativeSignedInput
import Paper7.NativeEuclidPrepare
import Paper7.NativeBinaryGeometrySplit

namespace Paper7.NativeIntegerResidueInput
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def start (n:Term h):Term h:=n.plus (.constant 1)
def residueAt (P n:Term h):Term h:=NativeSignedInput.output P (start n)
def program (P W n:Term h):Family h:=
  .seq (NativeSignedInput.family P (.constant 1) n (.constant 0) (start n))
    (.seq (copyTemplate P (residueAt P n) (.constant 0))
      (zeroTemplate (W.minus P) P))

theorem extended (P K R:ℕ) (small:R<2^P):
    BitStream.low (P+K) R []=BitStream.low P R []++BitStream.low K 0 []:=by
  rw [NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt small]

theorem computed (P W n:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (I:ℤ)
    (wide:P.eval v≤W.eval v) (small:I.natAbs<2^n.eval v)
    (raw:view m 1 (n.eval v)=(BitStream.low (n.eval v) I.natAbs []).reverse)
    (sign:m 0=PermissionDivisionSign.neg I):
    view (rows 0 m ((program P W n).rows v)) 0 (W.eval v)=
      BitStream.low (W.eval v) (I:Word (P.eval v)).val []:=by
  have dv:(start n).eval v=n.eval v+1:=rfl
  have lower:P.eval v≤(residueAt P n).eval v:=by
    simp only [residueAt,NativeSignedInput.output,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
      Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  let s1:=rows 0 m ((NativeSignedInput.family P (.constant 1) n (.constant 0) (start n)).rows v)
  let s2:=rows 0 s1 (copyRows (P.eval v) ((residueAt P n).eval v) 0)
  let s3:=rows 0 s2 (zeroRows (W.eval v-P.eval v) (P.eval v))
  have load_:=NativeSignedInput.computed P (.constant 1:Term h) n (.constant 0) (start n) v m I
    (by change 1+n.eval v≤_;omega) (by change 0<_;omega) small raw sign
  have copied:view s2 0 (P.eval v)=BitStream.low (P.eval v) (I:Word (P.eval v)).val []:=
    (copy_value _ _ _ s1 (Or.inr (by omega))).trans load_.1
  have first:view s3 0 (P.eval v)=BitStream.low (P.eval v) (I:Word (P.eval v)).val []:=
    (NativeEuclidRound.zero_else _ _ _ _ s2 (Or.inl (by omega))).trans copied
  have last_:view s3 (P.eval v) (W.eval v-P.eval v)=BitStream.low (W.eval v-P.eval v) 0 []:=zero_value _ _ s2
  have combined:view s3 0 (P.eval v+(W.eval v-P.eval v))=
      BitStream.low (P.eval v+(W.eval v-P.eval v)) (I:Word (P.eval v)).val []:=by
    rw [extended _ _ _ (ZMod.val_lt _),view_append,Nat.zero_add,first,last_]
  rw [Nat.add_sub_of_le wide] at combined
  simp only [program,Family.rows,rows_append,copy_template,zero_template,Term.minus,Term.eval,Bin.eval]
  exact combined

end Paper7.NativeIntegerResidueInput
#print axioms Paper7.NativeIntegerResidueInput.computed
