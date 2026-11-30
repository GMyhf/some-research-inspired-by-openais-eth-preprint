import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinaryWords

/-! A single CRT arithmetic round uses full binary school products
and a ripple addition. Its public loops depend only on word width
and physical addresses, including when the modulus is exponentially
larger than the input width. -/
namespace Paper7.NativeCRTBinaryRound
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def next (w b:Term k):Term k:=(accTerm b w w).plus (w.plus (.constant 4))
def scratch (w b:Term k):Term k:=(accTerm b w w).plus w
def productAt (w b:Term k):Term k:=accTerm b w w
def resultAt (w b:Term k):Term k:=next w (next w b)
def family (w ma xa ca qa b:Term k):Family k:=
  .seq (mulTemplate w w ma qa b (scratch w b))
    (.seq (mulTemplate w w ma ca (next w b) (scratch w (next w b)))
      (addTemplate w xa (productAt w (next w b)) (resultAt w b)
        ((resultAt w b).plus w) false))

theorem computed (w ma xa ca qa b:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X c q:ℕ)
    (mq:ma.eval v+w.eval v≤b.eval v) (xq:xa.eval v+w.eval v≤b.eval v)
    (cq:ca.eval v+w.eval v≤b.eval v) (qq:qa.eval v+w.eval v≤b.eval v)
    (cb:c<2^(w.eval v)) (qb:q<2^(w.eval v))
    (mw:view mem (ma.eval v) (w.eval v)=BitStream.low (w.eval v) M [])
    (xw:view mem (xa.eval v) (w.eval v)=BitStream.low (w.eval v) X [])
    (cw:view mem (ca.eval v) (w.eval v)=BitStream.low (w.eval v) c [])
    (qw:view mem (qa.eval v) (w.eval v)=BitStream.low (w.eval v) q []):
    let out:=rows 0 mem ((family w ma xa ca qa b).rows v)
    view out ((productAt w b).eval v) (w.eval v)=BitStream.low (w.eval v) (M*q) [] ∧
      view out ((resultAt w b).eval v) (w.eval v)=BitStream.low (w.eval v) (X+M*c) [] ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let W:=w.eval v
  let B:=b.eval v
  let D:=B+3*W*W+W+4
  let E:=D+3*W*W+W+4
  let m1:=rows 0 mem (mulRows W W (ma.eval v) (qa.eval v) B (B+3*W*W+W))
  let m2:=rows 0 m1 (mulRows W W (ma.eval v) (ca.eval v) D (D+3*W*W+W))
  let m3:=rows 0 m2 (addRows W (xa.eval v) (acc D W W) E (E+W) false)
  have BD:B≤D:=by dsimp [D];omega
  have DE:D≤E:=by dsimp [E];omega
  have old1:∀j:ℕ,j<B→ m1 j=mem j:=mul_old W W (ma.eval v) (qa.eval v) B _ mem mq qq (by rfl)
  have first_:view m1 (acc B W W) W=BitStream.low W (M*q) []:=
    mul_value W W (ma.eval v) (qa.eval v) B _ M q mem mq qq (by rfl) qb mw qw
  have mw1:view m1 (ma.eval v) W=BitStream.low W M []:=
    (below_view mem m1 B _ W old1 mq).trans mw
  have cw1:view m1 (ca.eval v) W=BitStream.low W c []:=
    (below_view mem m1 B _ W old1 cq).trans cw
  have old2:∀j:ℕ,j<D→ m2 j=m1 j:=
    mul_old W W (ma.eval v) (ca.eval v) D _ m1 (mq.trans BD) (cq.trans BD) (by rfl)
  have second_:view m2 (acc D W W) W=BitStream.low W (M*c) []:=
    mul_value W W (ma.eval v) (ca.eval v) D _ M c m1 (mq.trans BD) (cq.trans BD) (by rfl) cb mw1 cw1
  have xw2:view m2 (xa.eval v) W=BitStream.low W X []:=
    (below_view m1 m2 D _ W old2 (xq.trans BD)).trans
      ((below_view mem m1 B _ W old1 xq).trans xw)
  have productFit:acc D W W+W≤E:=by dsimp [E,acc];omega
  have old3:∀j:ℕ,j<E→ m3 j=m2 j:=
    add_old W (xa.eval v) (acc D W W) E (E+W) m2 false (xq.trans (BD.trans DE)) productFit le_rfl
  have sum_:view m3 E W=BitStream.low W (X+M*c) []:=by
    simpa only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] using
      add_value W (xa.eval v) (acc D W W) E (E+W) X (M*c) m2 false
        (xq.trans (BD.trans DE)) productFit le_rfl xw2 second_
  have firstFit:acc B W W+W≤D:=by dsimp [D,acc];omega
  have first3:view m3 (acc B W W) W=BitStream.low W (M*q) []:=
    (below_view m2 m3 E _ W old3 (firstFit.trans DE)).trans
      ((below_view m1 m2 D _ W old2 firstFit).trans first_)
  have old:∀j:ℕ,j<B→ m3 j=mem j:=by
    intro j hj
    exact (old3 j (hj.trans_le (BD.trans DE))).trans
      ((old2 j (hj.trans_le BD)).trans (old1 j hj))
  dsimp only
  simp only [family,Family.rows,rows_append,mul_template,add_template,scratch,productAt,resultAt,
    next,acc_term,Term.plus,Term.eval,Bin.eval]
  exact ⟨first3,sum_,old⟩

theorem no_overflow (M X c q w:ℕ) (Mpos:0<M) (Xsmall:X<M) (csmall:c<q)
    (room:M*q<2^w):q<2^w ∧ c<2^w ∧ X+M*c<M*q ∧ X+M*c<2^w:=by
  have qM:q≤M*q:=by nlinarith
  have sum_:X+M*c<M*q:=by nlinarith
  exact ⟨qM.trans_lt room,csmall.trans (qM.trans_lt room),sum_,sum_.trans room⟩

end Paper7.NativeCRTBinaryRound
#print axioms Paper7.NativeCRTBinaryRound.computed
