import Paper7.NativeAKSCertificateProgram
import Paper7.NativeBitPredicateFold

namespace Paper7.NativeAKSSearch
open NativeAKS NativeBinary NativeAKSMachine WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (dst:Term h):Term h:=dst.plus (.constant 1)
def count (L:Term h):Term h:=(limitT L).minus (.constant 2)
def candidate (L n exponent dst:Term h):Family (h+1):=
  NativeAKSCertificateProgram.program (widthT L.up) (orderT L.up)
    ((Term.var (Fin.last h)).plus (.constant 3)) n.up exponent.up (work dst.up) L.up
def answer (dst:Term h):Term (h+1):=NativeAKSCertificateProgram.resultAt (work dst.up)
def program (L n exponent dst:Term h):Family h:=
  NativeBitPredicateFold.program (candidate L n exponent dst) (answer dst) dst (count L) (· || ·) false

theorem searched (L n exponent dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (large:1<N) (size:N<2^L.eval v)
    (nf:n.eval v+(widthT L).eval v≤dst.eval v) (ef:exponent.eval v+L.eval v≤dst.eval v)
    (nn:view m (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N [])
    (ne:view m (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L n exponent dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=
      (by classical exact decide (∃i<primeLimit (L.eval v)-2,BoundedCertificate N (L.eval v) (i+3)):Bool):=by
  classical
  have each (i:ℕ) (hi:i<(count L).eval v) (t:ℤ→Bool) (old:∀j:ℕ,j<dst.eval v → t j=m j):
      let out:=rows 0 t ((candidate L n exponent dst).rows (extend v i))
      (∀j:ℕ,j<dst.eval v+1 → out j=t j) ∧ out ((answer dst).eval (extend v i))=
        decide (BoundedCertificate N (L.eval v) (i+3)):=by
    have limit:i<primeLimit (L.eval v)-2:=by
      simpa only [count,Term.minus,Term.eval,Bin.eval,limit_value] using hi
    have nnow:view t (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=
      (below_view m t (dst.eval v) _ _ old nf).trans nn
    have enow:view t (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse:=
      (below_view m t (dst.eval v) _ _ old ef).trans ne
    have width:(widthT L.up).eval (extend v i)=(widthT L).eval v:=by
      rw [width_value,width_value,Term.lifted]
    have run_:=NativeAKSCertificateProgram.bounded_checked L.up ((Term.var (Fin.last h)).plus (.constant 3))
      n.up exponent.up (work dst.up) (extend v i) t
    simp only [Term.lifted,width,work,Term.plus,Term.eval,Bin.eval,extend,Fin.lastCases_last] at run_
    exact run_ N large size (by omega) (by omega) (by omega) (by omega) nnow enow
  have all_:=NativeBitPredicateFold.computed (candidate L n exponent dst) (answer dst) dst (count L) (· || ·) false v m
    (fun i=>decide (BoundedCertificate N (L.eval v) (i+3))) each
  rw [NativeBitPredicateFold.any_value] at all_
  have size_:(count L).eval v=primeLimit (L.eval v)-2:=by
    simp only [count,Term.minus,Term.eval,Bin.eval,limit_value]
  rw [size_] at all_
  refine ⟨all_.1,all_.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem certificate_equivalence (N L:ℕ) (large:1<N) (size:N<2^L):
    (PowerFree N ∧ ∃i<primeLimit L-2,BoundedCertificate N L (i+3)) ↔ N.Prime:=by
  constructor
  · rintro ⟨free,i,_,accepted⟩
    exact bounded_accepted_prime N L (i+3) large size free accepted
  · intro prime
    obtain ⟨r,lo,hi,accepted⟩:=prime_bounded_certificate N L prime size
    refine ⟨prime_powerFree N prime,r-3,by omega,?_⟩
    simpa only [Nat.sub_add_cancel lo] using accepted

end Paper7.NativeAKSSearch
#print axioms Paper7.NativeAKSSearch.searched
#print axioms Paper7.NativeAKSSearch.certificate_equivalence
