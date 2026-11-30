import Paper7.NativeBinaryReverse
import Paper7.NativeOneHotBinary

namespace Paper7.NativeCRTWordOperands
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def xAt (b w:Term k):Term k:=b.plus w
def cAt (b w:Term k):Term k:=(xAt b w).plus w
def qAt (b w:Term k):Term k:=(cAt b w).plus w
def limit (b w:Term k):Term k:=(qAt b w).plus w
def family (b w q ma xa bank:Term k):Family k:=
  .seq (NativeBinaryReverse.code w ma b)
    (.seq (NativeBinaryReverse.code w xa (xAt b w))
      (.seq (NativeOneHotBinary.code (w.minus (.constant 1)) q bank (cAt b w) (qAt b w))
        (NativeSmallBinary.into (w.minus (.constant 1)) q (limit b w) (qAt b w))))

theorem computed (b w q ma xa bank:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X c:ℕ)
    (wp:0<w.eval v) (cq:c<q.eval v)
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (bf:bank.eval v+q.eval v≤b.eval v)
    (mw:view mem (ma.eval v) (w.eval v)=(BitStream.low (w.eval v) M []).reverse)
    (xw:view mem (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse)
    (flags:∀j<q.eval v,mem (bank.eval v+j:ℕ)=decide (j=c)):
    let out:=rows 0 mem ((family b w q ma xa bank).rows v)
    view out (b.eval v) (w.eval v)=BitStream.low (w.eval v) M [] ∧
      view out ((xAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) X [] ∧
      view out ((cAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) c [] ∧
      view out ((qAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) (q.eval v) [] ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let m1:=rows 0 mem ((NativeBinaryReverse.code w ma b).rows v)
  let m2:=rows 0 m1 ((NativeBinaryReverse.code w xa (xAt b w)).rows v)
  let m3:=rows 0 m2 ((NativeOneHotBinary.code (w.minus (.constant 1)) q bank (cAt b w) (qAt b w)).rows v)
  let m4:=rows 0 m3 ((NativeSmallBinary.into (w.minus (.constant 1)) q (limit b w) (qAt b w)).rows v)
  have xloc:(xAt b w).eval v=b.eval v+w.eval v:=rfl
  have cloc:(cAt b w).eval v=(xAt b w).eval v+w.eval v:=rfl
  have qloc:(qAt b w).eval v=(cAt b w).eval v+w.eval v:=rfl
  have lend:(limit b w).eval v=(qAt b w).eval v+w.eval v:=rfl
  have pred:(w.minus (.constant 1)).eval v+1=w.eval v:=by change w.eval v-1+1=w.eval v;omega
  have one:=NativeBinaryReverse.reversed w ma b v mem mf
  have M1:view m1 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=by
    rw [one.1,mw,List.reverse_reverse]
  have X1:view m1 (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse:=
    (below_view mem m1 (b.eval v) _ _ one.2 xf).trans xw
  have two:=NativeBinaryReverse.reversed w xa (xAt b w) v m1 (by omega)
  have X2:view m2 ((xAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) X []:=by
    rw [two.1,X1,List.reverse_reverse]
  have flags2:∀j<q.eval v,m2 (bank.eval v+j:ℕ)=decide (j=c):=by
    intro j hj
    exact (two.2 _ (by omega)).trans ((one.2 _ (by omega)).trans (flags j hj))
  have three:=NativeOneHotBinary.written (w.minus (.constant 1)) q bank (cAt b w) (qAt b w) v m2 c cq
    (by omega) (by rw [pred];omega) flags2
  rw [pred] at three
  have four:=NativeSmallBinary.written (w.minus (.constant 1)) q (limit b w) (qAt b w) v m3
    (by rw [pred];omega)
  rw [pred] at four
  have M2:view m2 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=
    (below_view m1 m2 ((xAt b w).eval v) _ _ two.2 (by omega)).trans M1
  have M3:view m3 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=
    (below_view m2 m3 ((cAt b w).eval v) _ _ three.2 (by omega)).trans M2
  have M4:view m4 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=
    (below_view m3 m4 ((qAt b w).eval v) _ _ four.2 (by omega)).trans M3
  have X3:view m3 ((xAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) X []:=
    (below_view m2 m3 ((cAt b w).eval v) _ _ three.2 (by omega)).trans X2
  have X4:view m4 ((xAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) X []:=
    (below_view m3 m4 ((qAt b w).eval v) _ _ four.2 (by omega)).trans X3
  have C4:view m4 ((cAt b w).eval v) (w.eval v)=BitStream.low (w.eval v) c []:=
    (below_view m3 m4 ((qAt b w).eval v) _ _ four.2 (by omega)).trans three.1
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨M4,X4,C4,four.1,?_⟩
  intro j hj
  exact (four.2 j (by omega)).trans ((three.2 j (by omega)).trans ((two.2 j (by omega)).trans (one.2 j hj)))

end Paper7.NativeCRTWordOperands
#print axioms Paper7.NativeCRTWordOperands.computed
