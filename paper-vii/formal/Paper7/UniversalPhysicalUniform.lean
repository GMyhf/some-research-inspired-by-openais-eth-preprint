import Paper7.UniversalPhysicalGeneration

/-! The two uniform M4 transformations, expressed as concrete file
procedures with one call to the supplied generator or rewriter. The
callback's time bound is a hypothesis about that supplied algorithm;
no uniform algorithm is inferred from bare nonuniform circuit existence. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream NativeDfsActive.Storage PolynomialBounds

abbrev UniversalReply (s:ℕ) := BitStream.File (RawGate (UniversalExecution.Input s×Bool))
abbrev SourceReply (p:Source) := BitStream.File (RawGate (Fin p.inputs×Bool))

def fromGenerator {K:Type} [Zero K] [One K] (e:Constants K)
    (call:Tape→Option Tape) (source:Tape) : Option Tape := do
  let (p,rest)←(Reader.source source).1
  if rest≠[] then none else do
    let answer←call (unaryNat.bits p.size)
    rewriteRaw e source answer

theorem from_generator_file {K:Type} [Zero K] [One K] (e:Constants K)
    (G:∀s,UniversalReply s) (call:Tape→Option Tape)
    (prints:∀s,call (unaryNat.bits s)=some ((file (Reader.universalNames s)).bits (G s))) (p:Source) :
    fromGenerator e call (sourceFile.bits p)=some (result e p (G p.size)) := by
  simp [fromGenerator,(Reader.source_original p).1,prints,raw_result]

theorem from_generator_correct {K:Type} [Field K] (e:Constants K)
    (G:∀s,UniversalReply s)
    (correct:∀s,polynomial e (G s).2.1 (G s).2.2=(VerifierFamilies.E K).polynomial s) (p:Source) :
    polynomial e (rewritten e p (G p.size)).2.1 (rewritten e p (G p.size)).2.2=
      VerifierSoft.polynomial (R:=K) p.value := result_polynomial e p _ (correct p.size)

def toGenerator (call:Tape→Option Tape) (s:ℕ) : Option Tape :=
  call (sourceFile.bits (generateSource s).1)

theorem to_generator_file {K:Type} [Zero K] [One K] (e:Constants K)
    (R:∀p,SourceReply p) (call:Tape→Option Tape)
    (prints:∀p,call (sourceFile.bits p)=some ((file (targetNames p)).bits (R p))) (s:ℕ) :
    toGenerator call s=some ((file (Reader.universalNames s)).bits (unname e s (R (universalSource s)))) := by
  rw [toGenerator,generate_source,prints,universal_generator_bytes]

theorem to_generator_correct {K:Type} [Field K] (e:Constants K)
    (R:∀p,SourceReply p)
    (correct:∀p,polynomial e (R p).2.1 (R p).2.2=VerifierSoft.polynomial (R:=K) p.value) (s:ℕ) :
    polynomial e (unname e s (R (universalSource s))).2.1
      (unname e s (R (universalSource s))).2.2=(VerifierFamilies.E K).polynomial s :=
  universal_generator_value e s _ (correct _)

def backwardWork {K:Type} [Zero K] [One K] (e:Constants K) (G:∀s,UniversalReply s)
    (callTime:ℕ→ℕ) (p:Source) : ℕ :=
  (Reader.source (sourceFile.bits p)).2+(unaryNat.bits p.size).length+
    callTime p.size+actions e p (G p.size)

/-- The time of printing every used constant belongs to callTime. In
particular an arbitrary effective but slow field decoder is irrelevant. -/
theorem backward_polynomial {K:Type} [Zero K] [One K] (e:Constants K)
    (G:∀s,UniversalReply s) (callTime:ℕ→ℕ) (time:Bounded callTime)
    (printed:∀s,((file (Reader.universalNames s)).bits (G s)).length≤callTime s) :
    Small sourceLength (backwardWork e G callTime) := by
  have sz:Small sourceLength Source.size:=(Small.same sourceLength).of_le source_lower
  obtain ⟨C,d,bound⟩:=time
  have called:Small sourceLength (fun p=>callTime p.size):=
    (sz.polynomial C d).of_le (fun p=>bound p.size)
  have output:Small sourceLength (fun p=>oldLength p (G p.size)):=called.of_le (fun p=>printed p.size)
  obtain ⟨A,b,work⟩:=polynomial_overhead e
  have mixed:Small sourceLength (fun p=>sourceLength p+oldLength p (G p.size)):=
    (Small.same sourceLength).add output
  have own:Small sourceLength (fun p=>actions e p (G p.size)):=
    (mixed.polynomial A b).of_le (fun p=>work ⟨p,G p.size⟩)
  have parse:Small sourceLength (fun p=>(Reader.source (sourceFile.bits p)).2):=
    ((Small.same sourceLength).polynomial 75 2).of_le (fun p=>(Reader.source_original p).2)
  have request:Small sourceLength (fun p=>(unaryNat.bits p.size).length):=by
    simp only [Codec.bit_length,unaryNat]
    exact sz.add (Small.const sourceLength 1)
  exact ((parse.add request).add called).add own

def forwardWork (callTime:Source→ℕ) (s:ℕ) : ℕ := (generateSource s).2+callTime (universalSource s)

theorem forward_polynomial (callTime:Source→ℕ) (time:Small sourceLength callTime) :
    Bounded (forwardWork callTime) := by
  obtain ⟨C,d,bound⟩:=time
  have called:Bounded (fun s=>callTime (universalSource s)):=
    mono (fun s=>bound (universalSource s))
      (mul (const C) (power (add source_file_polynomial (const 1)) d))
  exact add generation_polynomial called

/-- All variable/gate names and every arithmetic operand used by the
adapter have a polynomial public bound. Constant payloads are already
part of oldLength; no semantic integer value of a field constant occurs. -/
theorem fields (p:Source) (q:Reply p) :
    p.inputs≤sourceLength p ∧ p.gates≤sourceLength p ∧ q.1≤oldLength p q ∧
    UniversalCodec.width p.size≤2+sourceLength p+(sourceLength p)^2 := by
  have h:p.size≤sourceLength p:=source_lower p
  have w:UniversalCodec.width p.size≤2+p.size+p.size^2:=clog_linear _
  have sq:=Nat.pow_le_pow_left h 2
  exact ⟨by unfold Source.size at h;omega,by unfold Source.size at h;omega,
    file_lower _ q,by omega⟩
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.from_generator_correct
#print axioms Paper7.UniversalPhysical.to_generator_correct
#print axioms Paper7.UniversalPhysical.backward_polynomial
#print axioms Paper7.UniversalPhysical.forward_polynomial
