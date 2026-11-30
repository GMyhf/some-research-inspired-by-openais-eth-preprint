import Paper7.NativeCRTMergeFile
import Paper7.NativeBinaryCopy

namespace Paper7.NativeCRTStateRound
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def flag (a w:Term k):Term k:=(a.plus w).plus w
def work (a w:Term k):Term k:=(flag a w).plus (.constant 1)
def family (a w q ra:Term k):Family k:=
  .seq (NativeCRTMergeBinary.family (work a w) q w a (a.plus w) ra)
    (copyTemplate (w.plus w) (NativeCRTMergeBinary.fileAt (work a w) q w) a)

theorem computed (a w q ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (wp:0<w.eval v) (prime:(q.eval v).Prime) (unit_:M%q.eval v≠0) (rq:r<q.eval v)
    (Mpos:0<M) (Xsmall:X<M) (room:M*q.eval v<2^(w.eval v))
    (rf:ra.eval v+w.eval v≤a.eval v)
    (mw:view mem (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) M)
    (xw:view mem (a.eval v+w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X)
    (rw_:view mem (ra.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) r):
    let out:=rows 0 mem ((family a w q ra).rows v)
    view out (a.eval v) (2*w.eval v)=
      NativeCRTMergeFile.file (w.eval v) (M*q.eval v) (NativeIntegerCRT.merge M X r (q.eval v)) ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  let mid:=rows 0 mem ((NativeCRTMergeBinary.family (work a w) q w a (a.plus w) ra).rows v)
  have work_: (work a w).eval v=a.eval v+w.eval v+w.eval v+1:=rfl
  have merged:=NativeCRTMergeBinary.computed (work a w) q w a (a.plus w) ra v mem M X r
    wp prime unit_ rq Mpos Xsmall room (by omega)
    (by change a.eval v+w.eval v+w.eval v≤_;omega) (by omega) mw xw rw_
  have geometry:=NativeCRTMergeBinary.layout (work a w) q w v
  have fits:a.eval v+2*w.eval v≤(NativeCRTMergeBinary.fileAt (work a w) q w).eval v:=by omega
  dsimp only
  simp only [family,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · have cp:=copy_value (2*w.eval v) (NativeCRTMergeBinary.fileAt (work a w) q w |>.eval v) (a.eval v) mid
      (Or.inr fits)
    rw [two_mul] at cp merged
    simpa only [two_mul] using cp.trans merged.1
  · intro j hj
    exact (copy_other _ _ _ j mid (Or.inl hj)).trans (merged.2 j (by omega))

end Paper7.NativeCRTStateRound
#print axioms Paper7.NativeCRTStateRound.computed
