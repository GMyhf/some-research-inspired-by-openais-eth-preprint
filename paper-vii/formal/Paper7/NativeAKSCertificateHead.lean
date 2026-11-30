import Paper7.NativeAKSScalarFlags
import Paper7.NativeSmallDivisors
import Paper7.NativeOrderLoop

namespace Paper7.NativeAKSCertificateHead
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def slot (dst:Term h) (i:ℕ):Term h:=dst.plus (.constant i)
def program (w K r n dst:Term h):Family h:=
  .seq (NativePrimeFlag.code r dst)
    (.seq (NativeAKSScalarFlags.nondivisor w r n (slot dst 1))
      (.seq (NativeSmallDivisors.program w r n (slot dst 2))
        (.seq (NativeOrderMachine.program w K r n (slot dst 3))
          (NativeAKSScalarFlags.bigger w r n (slot dst 4)))))

structure Bits (N K r c:ℕ) (m:ℤ→Bool):Prop where
  prime:m c=decide r.Prime
  nondivisor:m (c+1:ℕ)=decide (¬r∣N)
  small:m (c+2:ℕ)=(by classical exact decide (SmallDivisors N r):Bool)
  orders:m (c+3:ℕ)=decide (∀i<K,N^(i+1)%r≠1)
  bigger:m (c+4:ℕ)=decide (r<N)

theorem checked (w K r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:3≤r.eval v) (rf:r.eval v<2^w.eval v) (nfit:N<2^w.eval v)
    (powers:∀i,0 < i→i≤K.eval v→N^i<2^w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w K r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ Bits N (K.eval v) (r.eval v) (dst.eval v) out:=by
  have av (i:ℕ):(slot dst i).eval v=dst.eval v+i:=rfl
  let s:=rows 0 m ((NativePrimeFlag.code r dst).rows v)
  let t:=rows 0 s ((NativeAKSScalarFlags.nondivisor w r n (slot dst 1)).rows v)
  let u:=rows 0 t ((NativeSmallDivisors.program w r n (slot dst 2)).rows v)
  let z:=rows 0 u ((NativeOrderMachine.program w K r n (slot dst 3)).rows v)
  let out:=rows 0 z ((NativeAKSScalarFlags.bigger w r n (slot dst 4)).rows v)
  have p:=NativeAKSScalarFlags.prime_checked r dst v m rp
  have sn:view s (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m s (dst.eval v) _ _ p.1 nf).trans raw
  have nd:=NativeAKSScalarFlags.nondivisor_checked w r n (slot dst 1) v s N positive (by omega) rf nfit
    (by rw [av];omega) sn
  have tn:view t (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view s t ((slot dst 1).eval v) _ _ nd.1 (by rw [av];omega)).trans sn
  have sm:=NativeSmallDivisors.computed w r n (slot dst 2) v t N positive rf (by rw [av];omega) nfit tn
  have un:view u (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view t u ((slot dst 2).eval v) _ _ sm.1 (by rw [av];omega)).trans tn
  have ord:=NativeOrderMachine.computed w K r n (slot dst 3) v u N positive (by omega) rf powers
    (by rw [av];omega) un
  have zn:view z (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view u z ((slot dst 3).eval v) _ _ ord.1 (by rw [av];omega)).trans un
  have big:=NativeAKSScalarFlags.bigger_checked w r n (slot dst 4) v z N positive rf nfit (by rw [av];omega) zn
  simp only [av] at nd sm ord big
  have old:∀i:ℕ,i<dst.eval v → out i=m i:=fun i hi=>(big.1 i (by omega)).trans
    ((ord.1 i (by omega)).trans ((sm.1 i (by omega)).trans ((nd.1 i (by omega)).trans (p.1 i hi))))
  have b0:out (dst.eval v)=decide (r.eval v).Prime:=(big.1 _ (by omega)).trans ((ord.1 _ (by omega)).trans
    ((sm.1 _ (by omega)).trans ((nd.1 _ (by omega)).trans p.2)))
  have b1:out (dst.eval v+1:ℕ)=decide (¬r.eval v∣N):=(big.1 _ (by omega)).trans
    ((ord.1 _ (by omega)).trans ((sm.1 _ (by omega)).trans nd.2))
  have b2:out (dst.eval v+2:ℕ)=(by classical exact decide (SmallDivisors N (r.eval v)):Bool):=
    (big.1 _ (by omega)).trans ((ord.1 _ (by omega)).trans sm.2)
  have b3:out (dst.eval v+3:ℕ)=decide (∀i<K.eval v,N^(i+1)%r.eval v≠1):=(big.1 _ (by omega)).trans ord.2
  simp only [program,Family.rows,rows_append]
  exact ⟨old,⟨b0,b1,b2,b3,big.2⟩⟩

end Paper7.NativeAKSCertificateHead
#print axioms Paper7.NativeAKSCertificateHead.checked
