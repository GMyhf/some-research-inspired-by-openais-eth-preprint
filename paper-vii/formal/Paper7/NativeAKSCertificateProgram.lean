import Paper7.NativeAKSCertificateTail
import Paper7.NativeAKSConditionalCyclic
import Paper7.NativeAKSPublicTerms

namespace Paper7.NativeAKSCertificateProgram
open NativeAKS NativeBinary NativeAKSCertificateHead WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def resultAt (dst:Term h):Term h:=slot dst 7
def program (w K r n exponent dst len:Term h):Family h:=
  .seq (NativeAKSCertificateHead.program w K r n dst)
    (.seq (NativeAKSConditionalCyclic.program w r n exponent (slot dst 1) (slot dst 4) (slot dst 5) len)
      (NativeAKSCertificateTail.program dst))

theorem checked (w K r n exponent dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:3≤r.eval v) (rf:r.eval v<2^w.eval v) (nfit:N<2^w.eval v)
    (powers:∀i,0 < i→i≤K.eval v→N^i<2^w.eval v)
    (bounded:∀a<N,∀b<N,∀c<N,a*b+c<2^w.eval v) (size:N<2^len.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v) (ef:exponent.eval v+len.eval v≤dst.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N [])
    (ne:view m (exponent.eval v) (len.eval v)=(BitStream.low (len.eval v) N []).reverse):
    let out:=rows 0 m ((program w K r n exponent dst len).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out ((resultAt dst).eval v)=
      (by classical exact decide (NativeAKSCertificateTail.Certificate N (K.eval v) (r.eval v)):Bool):=by
  have av (i:ℕ):(slot dst i).eval v=dst.eval v+i:=rfl
  let first:=rows 0 m ((NativeAKSCertificateHead.program w K r n dst).rows v)
  let second:=rows 0 first ((NativeAKSConditionalCyclic.program w r n exponent
    (slot dst 1) (slot dst 4) (slot dst 5) len).rows v)
  have head:=NativeAKSCertificateHead.checked w K r n dst v m N positive rp rf nfit powers nf nn
  have nnNow:view first (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m first (dst.eval v) _ _ head.1 nf).trans nn
  have neNow:view first (exponent.eval v) (len.eval v)=(BitStream.low (len.eval v) N []).reverse:=
    (below_view m first (dst.eval v) _ _ head.1 ef).trans ne
  have cyc:=NativeAKSConditionalCyclic.computed w r n exponent (slot dst 1) (slot dst 4) (slot dst 5) len v first N
    (by omega) positive nfit bounded size (by rw [av];omega) (by rw [av];omega)
    (by rw [av,av];omega) (by rw [av,av];omega) nnNow neNow head.2.nondivisor head.2.bigger
  simp only [av] at cyc
  have bits:Bits N (K.eval v) (r.eval v) (dst.eval v) second:=
    ⟨(cyc.1 _ (by omega)).trans head.2.prime,(cyc.1 _ (by omega)).trans head.2.nondivisor,
      (cyc.1 _ (by omega)).trans head.2.small,(cyc.1 _ (by omega)).trans head.2.orders,
      (cyc.1 _ (by omega)).trans head.2.bigger⟩
  have tail:=NativeAKSCertificateTail.checked dst v second N (K.eval v) (r.eval v) bits cyc.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(tail.1 i hi).trans ((cyc.1 i (by omega)).trans (head.1 i hi)),tail.2⟩

theorem bounded_checked (L r n exponent dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (large:1<N) (size:N<2^L.eval v) (rp:3≤r.eval v) (rf:r.eval v≤primeLimit (L.eval v))
    (nf:n.eval v+(NativeAKSMachine.widthT L).eval v≤dst.eval v) (ef:exponent.eval v+L.eval v≤dst.eval v)
    (nn:view m (n.eval v) ((NativeAKSMachine.widthT L).eval v)=BitStream.low ((NativeAKSMachine.widthT L).eval v) N [])
    (ne:view m (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program (NativeAKSMachine.widthT L) (NativeAKSMachine.orderT L) r n exponent dst L).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out ((resultAt dst).eval v)=
      (by classical exact decide (BoundedCertificate N (L.eval v) (r.eval v)):Bool):=by
  have run_:=checked (NativeAKSMachine.widthT L) (NativeAKSMachine.orderT L) r n exponent dst L v m N
    (NativeAKSMachine.width_bounds L v).1 rp (NativeAKSMachine.parameter_fit L v _ rf)
    (NativeAKSMachine.number_fit L v N size)
    (fun i _ hi=>NativeAKSMachine.powers_fit L v N i size (by rwa [NativeAKSMachine.order_value] at hi))
    (NativeAKSMachine.products_fit L v N size) size nf ef nn ne
  rw [NativeAKSMachine.order_value] at run_
  refine ⟨run_.1,run_.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact NativeAKSCertificateTail.certificate_iff N (L.eval v) (r.eval v) (by omega) (by omega)

end Paper7.NativeAKSCertificateProgram
#print axioms Paper7.NativeAKSCertificateProgram.bounded_checked
