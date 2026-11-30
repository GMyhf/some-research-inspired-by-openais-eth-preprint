import Paper7.NativePublicDivision
import Paper7.NativePublicLess
import Paper7.NativePrimeFlag

namespace Paper7.NativeAKSScalarFlags
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (dst:Term h):Term h:=dst.plus (.constant 1)
def nondivisor (w r n dst:Term h):Family h:=NativeBitResultStore.program
  (NativePublicDivision.test w r (.constant 0) n (work dst)) (NativePublicDivision.flagAt w (work dst)) dst Bool.not
def bigger (w r n dst:Term h):Family h:=NativeBitResultStore.program
  (NativePublicLess.program w r n (work dst)) (NativePublicLess.flagAt w (work dst)) dst id

theorem prime_checked (r dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (large:3≤r.eval v):
    let out:=rows 0 m ((NativePrimeFlag.code r dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide ((r.eval v).Prime):=by
  have hit:=NativePrimeFlag.written r dst v m
  refine ⟨hit.2,hit.1.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h=>h.1,fun h=>⟨h,by omega⟩⟩

theorem nondivisor_checked (w r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:0<r.eval v) (rf:r.eval v<2^w.eval v)
    (nfit:N<2^w.eval v) (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((nondivisor w r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide (¬r.eval v∣N):=by
  have wv:(work dst).eval v=dst.eval v+1:=rfl
  have run_:=NativePublicDivision.tested w r (Term.constant 0) n (work dst) v m N positive rp rf
    (Nat.two_pow_pos _) nfit (by omega) raw
  have save:=NativeBitResultStore.stored (NativePublicDivision.test w r (.constant 0) n (work dst))
    (NativePublicDivision.flagAt w (work dst)) dst Bool.not v m (decide (N%r.eval v=0))
    (fun i hi=>run_.1 i (by omega)) run_.2
  refine ⟨save.1,save.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]

theorem bigger_checked (w r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rf:r.eval v<2^w.eval v) (nfit:N<2^w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((bigger w r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide (r.eval v<N):=by
  have wv:(work dst).eval v=dst.eval v+1:=rfl
  have run_:=NativePublicLess.compared w r n (work dst) v m N positive rf nfit (by omega) raw
  exact NativeBitResultStore.stored (NativePublicLess.program w r n (work dst)) (NativePublicLess.flagAt w (work dst))
    dst id v m (decide (r.eval v<N)) (fun i hi=>run_.1 i (by omega)) run_.2

end Paper7.NativeAKSScalarFlags
#print axioms Paper7.NativeAKSScalarFlags.nondivisor_checked
#print axioms Paper7.NativeAKSScalarFlags.bigger_checked
