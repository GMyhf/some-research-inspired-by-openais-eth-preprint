import Paper7.NativeCRTMultiplierProgram
import Paper7.NativePrimeResidueWord

/-! Read the original large binary operands, reduce all three words,
and calculate the CRT correction on the same physical memory. -/
namespace Paper7.NativeCRTResidues
open NativeBinary NativePrimeBinaryResidue WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def second (b q w:Term k):Term k:=top b q w
def third (b q w:Term k):Term k:=top (second b q w) q w
def limit (b q w:Term k):Term k:=top (third b q w) q w
def family (b q w ma xa ra:Term k):Family k:=
  .seq (NativePrimeBinaryResidue.family b q ma w)
    (.seq (NativePrimeBinaryResidue.family (second b q w) q xa w)
      (.seq (NativePrimeBinaryResidue.family (third b q w) q ra w)
        (NativeCRTMultiplier.program q (result b q w) (result (second b q w) q w)
          (result (third b q w) q w) (limit b q w))))

theorem top_space (b q w:Term k) (v:Fin k→ℕ):
    b.eval v≤(top b q w).eval v ∧ (result b q w).eval v+q.eval v=(top b q w).eval v:=by
  simp only [top,NativePrimeBinaryResidue.result,Term.plus,Term.eval,Bin.eval,Term.times_value]
  constructor
  · omega
  · ring

theorem computed (b q w ma xa ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (prime:(q.eval v).Prime) (unit_:M%q.eval v≠0) (rq:r<q.eval v)
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (rf:ra.eval v+w.eval v≤b.eval v)
    (Mb:M<2^(w.eval v)) (Xb:X<2^(w.eval v)) (rb:r<2^(w.eval v))
    (mw:view mem (ma.eval v) (w.eval v)=(BitStream.low (w.eval v) M []).reverse)
    (xw:view mem (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse)
    (rw_:view mem (ra.eval v) (w.eval v)=(BitStream.low (w.eval v) r []).reverse):
    let out:=rows 0 mem ((family b q w ma xa ra).rows v)
    (∀j<q.eval v,out ((limit b q w).eval v+j:ℕ)=
      decide (j=NativeIntegerCRT.multiplier M X r (q.eval v))) ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let m1:=rows 0 mem ((NativePrimeBinaryResidue.family b q ma w).rows v)
  let m2:=rows 0 m1 ((NativePrimeBinaryResidue.family (second b q w) q xa w).rows v)
  let m3:=rows 0 m2 ((NativePrimeBinaryResidue.family (third b q w) q ra w).rows v)
  have s1:=top_space b q w v
  have s2:=top_space (second b q w) q w v
  have s3:=top_space (third b q w) q w v
  have end1:(result b q w).eval v+q.eval v=(second b q w).eval v:=s1.2
  have end2:(result (second b q w) q w).eval v+q.eval v=(third b q w).eval v:=s2.2
  have B2:b.eval v≤(second b q w).eval v:=s1.1
  have B3:(second b q w).eval v≤(third b q w).eval v:=s2.1
  have B4:(third b q w).eval v≤(limit b q w).eval v:=s3.1
  have one:=NativePrimeBinaryResidue.word b q ma w v mem M prime.pos mf Mb mw
  have xw1:view m1 (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse:=
    (below_view mem m1 (b.eval v) _ _ one.2 xf).trans xw
  have two:=NativePrimeBinaryResidue.word (second b q w) q xa w v m1 X prime.pos
    (xf.trans B2) Xb xw1
  have rw2:view m2 (ra.eval v) (w.eval v)=(BitStream.low (w.eval v) r []).reverse:=
    (below_view m1 m2 ((second b q w).eval v) _ _ two.2 (rf.trans B2)).trans
      ((below_view mem m1 (b.eval v) _ _ one.2 rf).trans rw_)
  have three:=NativePrimeBinaryResidue.word (third b q w) q ra w v m2 r prime.pos
    (rf.trans (B2.trans B3)) rb rw2
  have mb:∀j<q.eval v,m3 ((result b q w).eval v+j:ℕ)=decide (j=M%q.eval v):=by
    intro j hj
    have low:(result b q w).eval v+j<(second b q w).eval v:=by omega
    exact (three.2 _ (low.trans_le B3)).trans ((two.2 _ low).trans (one.1 j hj))
  have xb:∀j<q.eval v,m3 ((result (second b q w) q w).eval v+j:ℕ)=decide (j=X%q.eval v):=by
    intro j hj
    have low:(result (second b q w) q w).eval v+j<(third b q w).eval v:=by omega
    exact (three.2 _ low).trans (two.1 j hj)
  have rb_:∀j<q.eval v,m3 ((result (third b q w) q w).eval v+j:ℕ)=decide (j=r):=by
    intro j hj
    simpa only [Nat.mod_eq_of_lt rq] using three.1 j hj
  have last_:=NativeCRTMultiplier.computed q (result b q w) (result (second b q w) q w)
    (result (third b q w) q w) (limit b q w) v m3 M X r prime unit_ rq
    (s1.2.le.trans (B3.trans B4)) (s2.2.le.trans B4) s3.2.le mb xb rb_
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨last_.1,?_⟩
  intro j hj
  exact (last_.2 j (hj.trans_le (B2.trans (B3.trans B4)))).trans
    ((three.2 j (hj.trans_le (B2.trans B3))).trans ((two.2 j (hj.trans_le B2)).trans (one.2 j hj)))

end Paper7.NativeCRTResidues
#print axioms Paper7.NativeCRTResidues.computed
