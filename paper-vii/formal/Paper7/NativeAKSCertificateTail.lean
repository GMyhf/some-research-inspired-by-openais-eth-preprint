import Paper7.NativeAKSCertificateHead
import Paper7.NativeAKSBoundedCertificate

namespace Paper7.NativeAKSCertificateTail
open NativeAKS NativeBinary NativeAKSCertificateHead WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def program (dst:Term h):Family h:=
  .seq (gateTemplate (slot dst 4) (slot dst 5) (slot dst 6) (fun b c=>!b || c))
    (.seq (gateTemplate dst (slot dst 1) (slot dst 7) (· && ·))
      (.seq (gateTemplate (slot dst 7) (slot dst 2) (slot dst 7) (· && ·))
        (.seq (gateTemplate (slot dst 7) (slot dst 3) (slot dst 7) (· && ·))
          (gateTemplate (slot dst 7) (slot dst 6) (slot dst 7) (· && ·)))))
def rowsList (c:ℕ):List Row:=[gate (c+4) (c+5) (c+6) (fun b c=>!b || c),
  gate c (c+1) (c+7) (· && ·),gate (c+7) (c+2) (c+7) (· && ·),
  gate (c+7) (c+3) (c+7) (· && ·),gate (c+7) (c+6) (c+7) (· && ·)]
theorem printed (dst:Term h) (v:Fin h→ℕ):(program dst).rows v=rowsList (dst.eval v):=rfl

theorem raw (dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((program dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v+7:ℕ)=((((m (dst.eval v) && m (dst.eval v+1:ℕ)) && m (dst.eval v+2:ℕ)) &&
        m (dst.eval v+3:ℕ)) && (!m (dst.eval v+4:ℕ) || m (dst.eval v+5:ℕ))):=by
  rw [printed]
  constructor
  · intro i hi
    have h6:(i:ℤ)≠(dst.eval v+6:ℕ):=by omega
    have h7:(i:ℤ)≠(dst.eval v+7:ℕ):=by omega
    simp only [rowsList,rows,gate_value,if_neg h6,if_neg h7]
  · simp (disch:=omega) [rowsList,rows,gate_value]

def Certificate (N K r:ℕ):Prop:=r.Prime ∧ ¬r∣N ∧ SmallDivisors N r ∧
  (∀i<K,N^(i+1)%r≠1) ∧ (N≤r ∨ CyclicTested N r)

theorem checked (dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N K r:ℕ)
    (bits:Bits N K r (dst.eval v) m)
    (cyclic:m (dst.eval v+5:ℕ)=(by classical exact decide (¬r∣N ∧ r<N ∧ CyclicTested N r):Bool)):
    let out:=rows 0 m ((program dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v+7:ℕ)=
      (by classical exact decide (Certificate N K r):Bool):=by
  classical
  have run_:=raw dst v m
  refine ⟨run_.1,run_.2.trans ?_⟩
  rw [bits.prime,bits.nondivisor,bits.small,bits.orders,bits.bigger,cyclic]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,
    decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt,Certificate]
  constructor
  · rintro ⟨⟨⟨⟨p,rn⟩,sm⟩,ord⟩,branch⟩
    refine ⟨p,rn,sm,ord,?_⟩
    rcases branch with small|⟨_,_,test⟩
    · exact Or.inl small
    · exact Or.inr test
  · rintro ⟨p,rn,sm,ord,branch⟩
    refine ⟨⟨⟨⟨p,rn⟩,sm⟩,ord⟩,?_⟩
    by_cases small:N≤r
    · exact Or.inl small
    · rcases branch with wrong|test
      · exact False.elim (small wrong)
      · exact Or.inr ⟨rn,by omega,test⟩

theorem certificate_iff (N L r:ℕ) (np:0<N) (rp:1<r):
    Certificate N (orderBudget L) r ↔ BoundedCertificate N L r:=by
  unfold Certificate BoundedCertificate
  rw [NativeOrderMachine.avoids_iff N (orderBudget L) r np rp]
  tauto

end Paper7.NativeAKSCertificateTail
#print axioms Paper7.NativeAKSCertificateTail.checked
