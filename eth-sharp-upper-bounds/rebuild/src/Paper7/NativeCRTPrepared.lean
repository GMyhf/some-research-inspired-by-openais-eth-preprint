import Paper7.NativeCRTResidues
import Paper7.NativeCRTWordOperands

namespace Paper7.NativeCRTPrepared
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def base (b q w:Term k):Term k:=(NativeCRTResidues.limit b q w).plus q
def family (b q w ma xa ra:Term k):Family k:=
  .seq (NativeCRTResidues.family b q w ma xa ra)
    (NativeCRTWordOperands.family (base b q w) w q ma xa (NativeCRTResidues.limit b q w))

theorem base_ge (b q w:Term k) (v:Fin k→ℕ):b.eval v≤(base b q w).eval v:=by
  have h1:=NativeCRTResidues.top_space b q w v
  have h2:=NativeCRTResidues.top_space (NativeCRTResidues.second b q w) q w v
  have h3:=NativeCRTResidues.top_space (NativeCRTResidues.third b q w) q w v
  have chain:b.eval v≤(NativeCRTResidues.limit b q w).eval v:=h1.1.trans (h2.1.trans h3.1)
  change b.eval v≤(NativeCRTResidues.limit b q w).eval v+q.eval v
  omega

theorem computed (b q w ma xa ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (wp:0<w.eval v) (prime:(q.eval v).Prime) (unit_:M%q.eval v≠0) (rq:r<q.eval v)
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (rf:ra.eval v+w.eval v≤b.eval v)
    (Mb:M<2^(w.eval v)) (Xb:X<2^(w.eval v)) (rb:r<2^(w.eval v))
    (mw:view mem (ma.eval v) (w.eval v)=(BitStream.low (w.eval v) M []).reverse)
    (xw:view mem (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse)
    (rw_:view mem (ra.eval v) (w.eval v)=(BitStream.low (w.eval v) r []).reverse):
    let out:=rows 0 mem ((family b q w ma xa ra).rows v)
    let p:=base b q w
    view out (p.eval v) (w.eval v)=BitStream.low (w.eval v) M [] ∧
      view out ((NativeCRTWordOperands.xAt p w).eval v) (w.eval v)=BitStream.low (w.eval v) X [] ∧
      view out ((NativeCRTWordOperands.cAt p w).eval v) (w.eval v)=
        BitStream.low (w.eval v) (NativeIntegerCRT.multiplier M X r (q.eval v)) [] ∧
      view out ((NativeCRTWordOperands.qAt p w).eval v) (w.eval v)=BitStream.low (w.eval v) (q.eval v) [] ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let mid:=rows 0 mem ((NativeCRTResidues.family b q w ma xa ra).rows v)
  let c:=NativeIntegerCRT.multiplier M X r (q.eval v)
  have one:=NativeCRTResidues.computed b q w ma xa ra v mem M X r prime unit_ rq mf xf rf Mb Xb rb mw xw rw_
  have newM:view mid (ma.eval v) (w.eval v)=(BitStream.low (w.eval v) M []).reverse:=
    (below_view mem mid (b.eval v) _ _ one.2 mf).trans mw
  have newX:view mid (xa.eval v) (w.eval v)=(BitStream.low (w.eval v) X []).reverse:=
    (below_view mem mid (b.eval v) _ _ one.2 xf).trans xw
  have space:=base_ge b q w v
  have cq:c<q.eval v:=Nat.mod_lt _ prime.pos
  have two:=NativeCRTWordOperands.computed (base b q w) w q ma xa (NativeCRTResidues.limit b q w)
    v mid M X c wp cq (mf.trans space) (xf.trans space) le_rfl newM newX one.1
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨two.1,two.2.1,two.2.2.1,two.2.2.2.1,?_⟩
  intro j hj
  exact (two.2.2.2.2 j (hj.trans_le space)).trans (one.2 j hj)

end Paper7.NativeCRTPrepared
#print axioms Paper7.NativeCRTPrepared.computed
