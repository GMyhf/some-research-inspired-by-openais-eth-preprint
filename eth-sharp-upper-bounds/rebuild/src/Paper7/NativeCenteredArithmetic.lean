import Paper7.AlgebraPermissionDivisionBits
import Paper7.NativeIntegerCRTCentered

namespace Paper7.NativeCenteredArithmetic
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def differenceAt (b w:Term k):Term k:=b.plus w
def scratch (b w:Term k):Term k:=(b.plus w).plus w
def flagAt (b w:Term k):Term k:=(scratch b w).plus (.constant 4)
def family (b w ma xa:Term k):Family k:=
  .seq (subTemplate w ma xa b (scratch b w))
    (lessTemplate w xa (differenceAt b w) (flagAt b w))

theorem computed (b w ma xa:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X:ℕ)
    (small:X<M) (room:M<2^(w.eval v))
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (mw:view mem (ma.eval v) (w.eval v)=BitStream.low (w.eval v) M [])
    (xw:view mem (xa.eval v) (w.eval v)=BitStream.low (w.eval v) X []):
    let out:=rows 0 mem ((family b w ma xa).rows v)
    view out ((differenceAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) (M-X) [] ∧
      out ((flagAt b w).eval v)=decide (2*X<M) ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let B:=b.eval v
  let W:=w.eval v
  let mid:=rows 0 mem (subRows W (ma.eval v) (xa.eval v) B (B+W+W))
  let out:=rows 0 mid (lessRows W (xa.eval v) (B+W) (B+W+W+4))
  have xb:X<2^W:=small.trans room
  have db:M-X<2^W:=(Nat.sub_le M X).trans_lt room
  have old:∀j:ℕ,j<B→ mid j=mem j:=sub_old W (ma.eval v) (xa.eval v) B (B+W+W) mem mf (by omega)
  have value:view mid (B+W) W=BitStream.low W (M-X) []:=by
    have h:=sub_value W (ma.eval v) (xa.eval v) B (B+W+W) M X mem mf xf (by omega) xb mw xw
    have eq:M+(2^W-1-X)+1=(M-X)+2^W:=by omega
    rw [eq] at h
    have reduced:((M-X)+2^W)%2^W=M-X:=by
      simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt db]
    have digits:BitStream.low W ((M-X)+2^W) []=BitStream.low W (M-X) []:=by
      rw [←low_mod W ((M-X)+2^W),reduced]
    exact h.trans digits
  have xmid:view mid (xa.eval v) W=BitStream.low W X []:=
    (below_view mem mid B _ W old xf).trans xw
  have before:∀j:ℕ,j<B+W+W+4→ out j=mid j:=
    PermissionDivisionBits.less_old W (xa.eval v) (B+W) (B+W+W+4) mid (by omega) (by omega)
  have cmp:out (B+W+W+4)=decide (2*X<M):=by
    have h:=less_value W (xa.eval v) (B+W) (B+W+W+4) X (M-X) mid
      (by omega) (by omega) xb db xmid value
    have iff_:X<M-X↔2*X<M:=by omega
    exact h.trans (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using iff_))
  have diff:view out (B+W) W=BitStream.low W (M-X) []:=
    (below_view mid out (B+W+W+4) (B+W) W before (by omega)).trans value
  dsimp only
  simp only [family,Family.rows,rows_append,sub_template,less_template,differenceAt,flagAt,scratch,
    Term.plus,Term.eval,Bin.eval]
  exact ⟨diff,cmp,fun j hj=>(before j (by omega)).trans (old j hj)⟩

end Paper7.NativeCenteredArithmetic
#print axioms Paper7.NativeCenteredArithmetic.computed
