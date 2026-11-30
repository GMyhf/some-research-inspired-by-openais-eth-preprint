import Paper7.CircuitLanguageCompressionClock
import Paper7.CircuitLanguageUnaryPhysicalEncoder
import Paper7.CircuitLanguageUnaryNP

/-! W supplies one fixed ordinary solver per short language. Its source
machine physically prints every query, rewinds, switches once and
runs the solver with fresh work tapes. The fixed exponent is chosen
before any input, including strings outside the unary alphabet. -/
namespace Paper7.CircuitLanguages.Preparation
open ReductionLanguages Filter

theorem strong_compressed (W : WeakNP) (L : Language)
    (family : ∀ k : ℕ,∃K : Language,∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃P : ℕ→ℕ,
       ∃g h : ℕ,NP K ∧ PrintsWithin D out f P ∧ PolyBound P ∧
         (∀x,(f x).1≤g*Fields.root k x.1+h) ∧ ∀x,K (f x)↔L x) : Strong L := by
  apply Cost.all_powers L
  intro k
  obtain ⟨K,D,out,f,P,g,h,mem,printed,poly,size,preserves⟩ := family k
  obtain ⟨S,T,solver,weak⟩ := W K mem
  obtain ⟨C,env⟩ := Cost.weak_envelope T weak
  let target := fun n=>C*2^(g*Fields.root k n+h)
  have bound (x : Input) : T (f x).1≤target x.1 :=
    (env _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (size x)))
  have comp := preimage printed solver bound
  obtain ⟨A,B,total⟩ := Cost.prepared_root poly k C g h
  refine ⟨call D out S,fun n=>P n+1+target n,A,B,?_,Eventually.of_forall total⟩
  intro x
  obtain ⟨t,le,stop,ok⟩ := comp x
  exact ⟨t,le,stop,ok.trans (preserves x)⟩

end Paper7.CircuitLanguages.Preparation

namespace Paper7.CircuitLanguages.Unary
open Preparation ReductionLanguages

theorem weak_strong (W : WeakNP) (L : Language) (H : NP L)
    (one : ∀x,L x→Fields.bits x=source x.1) : Strong L := by
  apply strong_compressed W L
  intro k
  exact ⟨language L k,warm (UnaryPhysical.program k),Relativized.Counter.port 13,UnaryPhysical.query k,
    UnaryPhysical.rawFee k,2*k+3,4,short_NP L H k,UnaryPhysical.printer k,UnaryPhysical.polynomial k,
    UnaryPhysical.short k,UnaryPhysical.correct k L one⟩

end Paper7.CircuitLanguages.Unary
#print axioms Paper7.CircuitLanguages.Preparation.strong_compressed
#print axioms Paper7.CircuitLanguages.Unary.weak_strong
