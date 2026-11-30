import Paper7.FeatureInterfaceArchive
import Paper7.FeatureInterfaceGrowth
import Paper7.NativeDfsFileCallSpace

/-! The quantifiers of U2's conditional time consequence. The class is
fixed first. Every realized computation has one actual generated finite
feature archive and a local certificate against its own original graph.
One fixed ordinary transducer and fixed polynomial exponents pay for
acquisition, including every scalar's encoded bytes. -/

namespace Paper7.FeatureInterface

open SharedCircuit TreeDescent MvPolynomial PolynomialBounds
open BitStream ReductionLanguages CircuitLanguages NativeDfsControl

variable {K : Type} [Field K]

structure Implementation (Class : ℕ → Type) (r : ℕ → ℕ)
    (counts : ∀ N, (Fin (r N) → Bool) → K) where
  time : ∀ N, Class N → ℕ
  input : ∀ N, Class N → Tape
  value : Tape → K
  archive : ∀ N, Class N → Archive.Description (r N)
  certificate : ∀ N q, Archive.LocalCertificate value (archive N q) (counts N)
  generator : Decider
  output : Fin generator.k
  acquisitionC : ℕ
  acquisitionD : ℕ
  acquired : ∀ N q, ∃ t ≤ acquisitionC*(N+time N q+1)^acquisitionD,
    FileCall.Returns generator output (Fields.word (input N q))
      (Fields.word (Archive.file (archive N q))) t
      (acquisitionC*(N+time N q+1)^acquisitionD) ∧
    (Archive.file (archive N q)).length ≤ t

structure UniformBounds {Class : ℕ → Type} {r : ℕ → ℕ}
    {counts : ∀ N, (Fin (r N) → Bool) → K} (h : Implementation Class r counts) where
  sizeC : ℕ
  sizeD : ℕ
  widthC : ℕ
  threshold : ℕ
  sizes : ∀ N, threshold ≤ N → ∀ q,
    Archive.records (h.archive N q) ≤ sizeC*(N+h.time N q+1)^sizeD ∧
    Archive.dimension (h.archive N q) ≤ sizeC*(N+h.time N q+1)^sizeD ∧
    r N ≤ sizeC*(N+h.time N q+1)^sizeD
  width : ∀ N, threshold ≤ N → ∀ q,
    (Archive.width (h.archive N q) : ℝ) ≤ widthC*Real.logb 2 ((N+h.time N q+2 : ℕ) : ℝ)

variable {Class : ℕ → Type} {r : ℕ → ℕ} {counts : ∀ N, (Fin (r N) → Bool) → K}

theorem acquisition_is_paid (h : Implementation Class r counts) (run : ∀ N, Class N)
    (time : Bounded (fun N => h.time N (run N))) :
    Bounded (fun N => (Archive.file (h.archive N (run N))).length) := by
  have size := add (add identity time) (const 1)
  have cap := mul (const h.acquisitionC) (power size h.acquisitionD)
  obtain ⟨A,e,hcap⟩ := cap
  refine ⟨A,e,fun N => ?_⟩
  obtain ⟨t,ht,_,printed⟩ := h.acquired N (run N)
  exact (printed.trans ht).trans (hcap N)


end Paper7.FeatureInterface
#print axioms Paper7.FeatureInterface.acquisition_is_paid
