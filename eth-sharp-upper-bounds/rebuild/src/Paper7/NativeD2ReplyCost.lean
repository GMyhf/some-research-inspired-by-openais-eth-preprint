import Paper7.NativeD2ReplyFile
import Paper7.NativeIntegerContractionBound

namespace Paper7.NativeD2ReplyInteger
open NativeD2ReplySource ReductionLanguages CircuitLanguages CircuitLanguages.Preparation

def sourceMajorant (s:ℕ):ℕ:=8*(s+(NormalBarrier.Isolation.cap s+1)*((1+s*NormalBarrier.Isolation.cap s)*s)+1)

theorem source_bound (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    (source B n v c).1≤sourceMajorant (B+n+v):=by
  let s:=B+n+v
  have cap:NormalBarrier.Isolation.cap B≤NormalBarrier.Isolation.cap s:=by
    unfold NormalBarrier.Isolation.cap
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by dsimp only [s];omega) 2)
  have cnt:count B≤NormalBarrier.Isolation.cap s+1:=by unfold count;omega
  have len:length B v≤1+s*NormalBarrier.Isolation.cap s:=by
    unfold length
    exact Nat.add_le_add_left (Nat.mul_le_mul (by dsimp only [s];omega) (by omega)) 1
  have product_:count B*(length B v*n)≤(NormalBarrier.Isolation.cap s+1)*((1+s*NormalBarrier.Isolation.cap s)*s):=
    Nat.mul_le_mul cnt (Nat.mul_le_mul len (by dsimp only [s];omega))
  rw [source_length]
  exact Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.add_le_add_left product_ s) 1)

theorem original_clock (A e:ℕ):∃C d:ℕ,∀B n v:ℕ,∀c:ℕ→ℕ→ℕ,
    A*((source B n v c).1+1)^e≤C*(B+n+v+1)^d:=by
  have p:PolyBound (fun s=>A*(sourceMajorant s+1)^e):=by
    unfold sourceMajorant NormalBarrier.Isolation.cap
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,bound⟩:=p
  refine ⟨C,d,?_⟩
  intro B n v c
  exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right (source_bound B n v c) 1) e)).trans (bound (B+n+v))

theorem original_heights:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      CircuitLanguages.Preparation.PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀M v:ℕ,∀weights:Fin v→(Fin M→Bool)→ℤ,∀b:Fin v→ℕ,
        (∀i σ,(weights i σ).natAbs≤2^(b i))→
        Fields.bits
          (f (source (M+∑i,b i+2) (M+1) v (histogram weights)))=
          NativeCRTIntegerFile.file (M+∑i,b i+2) (NativeIntegerMonomial.contraction weights):=by
  obtain ⟨D,o,f,A,e,run_,law⟩:=original_replies
  exact ⟨D,o,f,A,e,run_,fun M v weights b h=>law (M+∑i,b i+2) M v weights
    (NativeIntegerMonomial.printed_bound weights b h)⟩

end Paper7.NativeD2ReplyInteger
#print axioms Paper7.NativeD2ReplyInteger.original_clock
#print axioms Paper7.NativeD2ReplyInteger.original_heights
