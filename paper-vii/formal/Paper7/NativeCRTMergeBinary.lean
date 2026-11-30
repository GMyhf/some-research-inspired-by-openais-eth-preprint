import Paper7.NativeCRTPrepared
import Paper7.NativeCRTBinaryRound

/-! Complete physical CRT merge: source bits, residues, inverse,
binary products, addition, and two standard-order output words. -/
namespace Paper7.NativeCRTMergeBinary
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def arithmeticBase (b q w:Term k):Term k:=NativeCRTWordOperands.limit (NativeCRTPrepared.base b q w) w
def modulusAt (b q w:Term k):Term k:=NativeCRTBinaryRound.productAt w (arithmeticBase b q w)
def valueAt (b q w:Term k):Term k:=NativeCRTBinaryRound.resultAt w (arithmeticBase b q w)
def fileAt (b q w:Term k):Term k:=(valueAt b q w).plus (w.plus (.constant 4))
def family (b q w ma xa ra:Term k):Family k:=
  let p:=NativeCRTPrepared.base b q w
  .seq (NativeCRTPrepared.family b q w ma xa ra)
    (.seq (NativeCRTBinaryRound.family w p (NativeCRTWordOperands.xAt p w)
      (NativeCRTWordOperands.cAt p w) (NativeCRTWordOperands.qAt p w) (arithmeticBase b q w))
      (.seq (NativeBinaryReverse.code w (modulusAt b q w) (fileAt b q w))
        (NativeBinaryReverse.code w (valueAt b q w) ((fileAt b q w).plus w))))

theorem layout (b q w:Term k) (v:Fin k→ℕ):
    b.eval v≤(arithmeticBase b q w).eval v ∧
      (arithmeticBase b q w).eval v≤(fileAt b q w).eval v ∧
      (modulusAt b q w).eval v+w.eval v≤(fileAt b q w).eval v ∧
      (valueAt b q w).eval v+w.eval v≤(fileAt b q w).eval v:=by
  have low:=NativeCRTPrepared.base_ge b q w v
  simp only [arithmeticBase,NativeCRTWordOperands.limit,NativeCRTWordOperands.qAt,
    NativeCRTWordOperands.cAt,NativeCRTWordOperands.xAt,modulusAt,valueAt,fileAt,
    NativeCRTBinaryRound.productAt,NativeCRTBinaryRound.resultAt,NativeCRTBinaryRound.next,
    acc_term,acc,Term.plus,Term.eval,Bin.eval]
  omega

theorem computed (b q w ma xa ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (wp:0<w.eval v) (prime:(q.eval v).Prime) (unit_:M%q.eval v≠0) (rq:r<q.eval v)
    (Mpos:0<M) (Xsmall:X<M) (room:M*q.eval v<2^(w.eval v))
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (rf:ra.eval v+w.eval v≤b.eval v)
    (mw:view mem (ma.eval v) (w.eval v)=(BitStream.low (w.eval v) M []).reverse)
    (xw:view mem (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse)
    (rw_:view mem (ra.eval v) (w.eval v)=(BitStream.low (w.eval v) r []).reverse):
    let out:=rows 0 mem ((family b q w ma xa ra).rows v)
    view out ((fileAt b q w).eval v) (2*w.eval v)=
      (BitStream.low (w.eval v) (M*q.eval v) []).reverse++
        (BitStream.low (w.eval v) (NativeIntegerCRT.merge M X r (q.eval v)) []).reverse ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let p:=NativeCRTPrepared.base b q w
  let A:=arithmeticBase b q w
  let c:=NativeIntegerCRT.multiplier M X r (q.eval v)
  let m1:=rows 0 mem ((NativeCRTPrepared.family b q w ma xa ra).rows v)
  let m2:=rows 0 m1 ((NativeCRTBinaryRound.family w p (NativeCRTWordOperands.xAt p w)
    (NativeCRTWordOperands.cAt p w) (NativeCRTWordOperands.qAt p w) A).rows v)
  let m3:=rows 0 m2 ((NativeBinaryReverse.code w (modulusAt b q w) (fileAt b q w)).rows v)
  let m4:=rows 0 m3 ((NativeBinaryReverse.code w (valueAt b q w) ((fileAt b q w).plus w)).rows v)
  have cq:c<q.eval v:=Nat.mod_lt _ prime.pos
  have bounds:=NativeCRTBinaryRound.no_overflow M X c (q.eval v) (w.eval v) Mpos Xsmall cq room
  have Mb:M<2^(w.eval v):=by nlinarith [prime.two_le]
  have Xb:X<2^(w.eval v):=Xsmall.trans Mb
  have rb:r<2^(w.eval v):=rq.trans bounds.1
  have one:=NativeCRTPrepared.computed b q w ma xa ra v mem M X r wp prime unit_ rq mf xf rf
    Mb Xb rb mw xw rw_
  have fits:p.eval v+w.eval v≤A.eval v ∧
      (NativeCRTWordOperands.xAt p w).eval v+w.eval v≤A.eval v ∧
      (NativeCRTWordOperands.cAt p w).eval v+w.eval v≤A.eval v ∧
      (NativeCRTWordOperands.qAt p w).eval v+w.eval v≤A.eval v:=by
    simp only [A,arithmeticBase,p,NativeCRTWordOperands.limit,NativeCRTWordOperands.qAt,
      NativeCRTWordOperands.cAt,NativeCRTWordOperands.xAt,Term.plus,Term.eval,Bin.eval]
    omega
  have two:=NativeCRTBinaryRound.computed w p (NativeCRTWordOperands.xAt p w)
    (NativeCRTWordOperands.cAt p w) (NativeCRTWordOperands.qAt p w) A v m1 M X c (q.eval v)
    fits.1 fits.2.1 fits.2.2.1 fits.2.2.2 bounds.2.1 bounds.1 one.1 one.2.1 one.2.2.1 one.2.2.2.1
  have geo:=layout b q w v
  have three:=NativeBinaryReverse.reversed w (modulusAt b q w) (fileAt b q w) v m2 geo.2.2.1
  have M3:view m3 ((fileAt b q w).eval v) (w.eval v)=
      (BitStream.low (w.eval v) (M*q.eval v) []).reverse:=by
    exact three.1.trans (congrArg List.reverse two.1)
  have X3:view m3 ((valueAt b q w).eval v) (w.eval v)=BitStream.low (w.eval v) (X+M*c) []:=
    (below_view m2 m3 ((fileAt b q w).eval v) _ _ three.2 geo.2.2.2).trans two.2.1
  have four:=NativeBinaryReverse.reversed w (valueAt b q w) ((fileAt b q w).plus w) v m3
    (geo.2.2.2.trans (Nat.le_add_right ..))
  have X4:view m4 ((fileAt b q w).eval v+w.eval v) (w.eval v)=
      (BitStream.low (w.eval v) (X+M*c) []).reverse:=four.1.trans (congrArg List.reverse X3)
  have M4:view m4 ((fileAt b q w).eval v) (w.eval v)=
      (BitStream.low (w.eval v) (M*q.eval v) []).reverse:=
    (below_view m3 m4 (((fileAt b q w).plus w).eval v) _ _ four.2 le_rfl).trans M3
  have entire:view m4 ((fileAt b q w).eval v) (2*w.eval v)=
      (BitStream.low (w.eval v) (M*q.eval v) []).reverse++
        (BitStream.low (w.eval v) (NativeIntegerCRT.merge M X r (q.eval v)) []).reverse:=by
    rw [two_mul,view_append,M4,X4]
    rfl
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨entire,?_⟩
  intro j hj
  have ja:j<A.eval v:=hj.trans_le geo.1
  have jf:j<(fileAt b q w).eval v:=ja.trans_le geo.2.1
  exact (four.2 j (by change j<(fileAt b q w).eval v+w.eval v;omega)).trans
    ((three.2 j jf).trans ((two.2.2 j ja).trans (one.2.2.2.2 j hj)))

end Paper7.NativeCRTMergeBinary
#print axioms Paper7.NativeCRTMergeBinary.computed
