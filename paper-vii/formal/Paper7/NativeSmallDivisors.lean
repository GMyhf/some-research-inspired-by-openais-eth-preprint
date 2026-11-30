import Paper7.NativeDivisorTest
import Paper7.NativeBitPredicateFold
import Paper7.NativeAKSCorrectness

namespace Paper7.NativeSmallDivisors
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (dst:Term h):Term h:=dst.plus (.constant 1)
def count (r:Term h):Term h:=r.minus (.constant 1)
def body (w n dst:Term h):Family (h+1):=
  NativeDivisorTest.program w.up ((Term.var (Fin.last h)).plus (.constant 2)) n.up (work dst.up)
def answer (w dst:Term h):Term (h+1):=NativeDivisorTest.resultAt w.up (work dst.up)
def program (w r n dst:Term h):Family h:=
  NativeBitPredicateFold.program (body w n dst) (answer w dst) dst (count r) (· && ·) true

theorem conditions (N r:ℕ):
    (∀i<r-1,i+2∣N → N=i+2) ↔ NativeAKS.SmallDivisors N r:=by
  constructor
  · intro all_ d lo hi dvd
    have h:=all_ (d-2) (by omega)
    rw [Nat.sub_add_cancel lo] at h
    exact h dvd
  · intro all_ i hi dvd
    exact all_ (i+2) (by omega) (by omega) dvd

theorem computed (w r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rf:r.eval v<2^w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v) (nfit:N<2^w.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=(by classical exact decide (NativeAKS.SmallDivisors N (r.eval v)):Bool):=by
  have each (i:ℕ) (hi:i<(count r).eval v) (t:ℤ→Bool) (old:∀j:ℕ,j<dst.eval v → t j=m j):
      let out:=rows 0 t ((body w n dst).rows (extend v i))
      (∀j:ℕ,j<dst.eval v+1 → out j=t j) ∧
        out ((answer w dst).eval (extend v i))=decide (i+2∣N → N=i+2):=by
    change i<r.eval v-1 at hi
    have nnow:view t (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
      (below_view m t (dst.eval v) _ _ old nf).trans raw
    have run_:=NativeDivisorTest.tested w.up ((Term.var (Fin.last h)).plus (.constant 2)) n.up
      (work dst.up) (extend v i) t
    repeat rw [Term.lifted] at run_
    simp only [work,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] at run_
    exact run_ N positive (by omega) (by omega) nfit (by omega) nnow
  have all_:=NativeBitPredicateFold.computed (body w n dst) (answer w dst) dst (count r) (· && ·) true v m
    (fun i=>decide (i+2∣N → N=i+2)) each
  rw [NativeBitPredicateFold.all_value] at all_
  refine ⟨all_.1,all_.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,count,Term.minus,Term.eval,Bin.eval]
  exact conditions N (r.eval v)

end Paper7.NativeSmallDivisors
#print axioms Paper7.NativeSmallDivisors.computed
