import Paper7.NativeAKSSearch
import Paper7.NativePowerFreeProgram

namespace Paper7.NativeAKSPrimalityProgram
open NativeAKS NativeBinary NativeAKSMachine WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def searchAt (dst:Term h):Term h:=dst.plus (.constant 1)
def program (L n exponent dst:Term h):Family h:=
  .seq (NativePowerFreeMachine.program (widthT L) L n dst)
    (.seq (NativeAKSSearch.program L n exponent (searchAt dst))
      (gateTemplate dst (searchAt dst) dst (· && ·)))

theorem checked (L n exponent dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (large:1<N) (size:N<2^L.eval v)
    (nf:n.eval v+(widthT L).eval v≤dst.eval v) (ef:exponent.eval v+L.eval v≤dst.eval v)
    (nn:view m (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N [])
    (ne:view m (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L n exponent dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide N.Prime:=by
  classical
  have sv:(searchAt dst).eval v=dst.eval v+1:=rfl
  let first:=rows 0 m ((NativePowerFreeMachine.program (widthT L) L n dst).rows v)
  let second:=rows 0 first ((NativeAKSSearch.program L n exponent (searchAt dst)).rows v)
  have free:=NativePowerFreeMachine.computed (widthT L) L n dst v m N large size (width_bounds L v).2.2.1
    nf (number_fit L v N size) nn
  have nnNow:view first (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=
    (below_view m first (dst.eval v) _ _ free.1 nf).trans nn
  have neNow:view first (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse:=
    (below_view m first (dst.eval v) _ _ free.1 ef).trans ne
  have search:=NativeAKSSearch.searched L n exponent (searchAt dst) v first N large size
    (by omega) (by omega) nnNow neNow
  have fb:second (dst.eval v)=decide (PowerFree N):=(search.1 _ (by omega)).trans free.2
  have sb:second ((searchAt dst).eval v)=decide (∃i<primeLimit (L.eval v)-2,BoundedCertificate N (L.eval v) (i+3)):=search.2
  simp only [program,Family.rows,rows_append,gateTemplate,rows]
  constructor
  · intro i hi
    change writeRow 0 second (gate (dst.eval v) ((searchAt dst).eval v) (dst.eval v) (· && ·)) i=m i
    rw [gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
    exact (search.1 i (by omega)).trans (free.1 i hi)
  · change writeRow 0 second (gate (dst.eval v) ((searchAt dst).eval v) (dst.eval v) (· && ·)) (dst.eval v)=_
    rw [gate_value,if_pos rfl,fb,sb]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact NativeAKSSearch.certificate_equivalence N (L.eval v) large size

end Paper7.NativeAKSPrimalityProgram
#print axioms Paper7.NativeAKSPrimalityProgram.checked
