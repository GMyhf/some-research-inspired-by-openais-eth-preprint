import Paper7.UniversalPhysicalParser
import Paper7.NativeDfsFileBounds

/-! Complete M4 reverse file pass, including the original source parser,
opaque-constant arithmetic parser, actual hard-pin queries, raw suffix
writer and final framed output. Costs distinguish field/control steps from
bit copies; all non-field indices are polynomially bounded. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream NativeDfsActive.Storage

def targetNames (p:Source) : Codec (Fin p.inputs×Bool) := (address p.inputs).pair Codec.flag
abbrev Reply (p:Source) := BitStream.File (RawGate (UniversalExecution.Input p.size×Bool))

def rewritten {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) :
    BitStream.File (RawGate (Fin p.inputs×Bool)) :=
  ⟨q.1,(write e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork q.2.1).body,q.2.2⟩

def result {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) : Tape :=
  (file (targetNames p)).bits (rewritten e p q)

def rewriteRaw {K:Type} [Zero K] [One K] (e:Constants K) (sourceBytes circuitBytes:Tape) : Option Tape := do
  let (p,tail)←(Reader.source sourceBytes).1
  if tail≠[] then none else do
    let (q,rest)←(Reader.file (Reader.universalNameRead p.size) circuitBytes).1
    if rest≠[] then none else some (result e p q)

theorem raw_result {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) :
    rewriteRaw e (sourceFile.bits p) ((file (Reader.universalNames p.size)).bits q)=some (result e p q) := by
  simp [rewriteRaw,(Reader.source_original p).1,(Reader.arithmetic_original q).1]

theorem result_polynomial {K:Type} [Field K] (e:Constants K) (p:Source) (q:Reply p)
    (correct:polynomial e q.2.1 q.2.2=(VerifierFamilies.E K).polynomial p.size) :
    polynomial e (rewritten e p q).2.1 (rewritten e p q).2.2=
      VerifierSoft.polynomial (R:=K) p.value := by
  change polynomial e (write e _ _ _ _ q.2.1).body q.2.2=_
  rw [(written e _ _ _ _ q.2.1).1]
  exact original e p q.2.1 q.2.2 correct

def oldLength (p:Source) (q:Reply p) : ℕ := ((file (Reader.universalNames p.size)).bits q).length
def sourceLength (p:Source) : ℕ := (sourceFile.bits p).length
def queryBound (p:Source) : ℕ := p.size+40*(UniversalCodec.width p.size)^2+80*UniversalCodec.width p.size+11

theorem result_length {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) :
    (result e p q).length≤oldLength p q+q.1*(addressWidth p.inputs+2*e.budget+4) := by
  have h:=(write_work e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork
    (addressWidth p.inputs+1) (queryBound p) (fun _=>le_rfl) p.pin_work q.2.1).1
  have w:=written e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork q.2.1
  have extra:addressWidth p.inputs+1+2*e.budget+3=addressWidth p.inputs+2*e.budget+4:=by omega
  rw [extra] at h
  rw [w.2.2.2,w.2.1,Codec.bit_length] at h
  unfold result oldLength rewritten
  rw [Codec.bit_length,Codec.bit_length,w.1]
  change 2*addressWidth (q.1+1)+1+
      ((BitStream.program (record (targetNames p)) q.1).size (replace e p.actualPin q.2.1)+addressWidth q.1)≤
    2*addressWidth (q.1+1)+1+
      ((BitStream.program (record (Reader.universalNames p.size)) q.1).size q.2.1+addressWidth q.1)+_
  omega

/-- Sum the executed decoder actions, true record/constant bit copies,
hard-pin arithmetic/scan work and the final output pass. -/
def actions {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) : ℕ :=
  let w:=write e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork q.2.1
  (Reader.source (sourceFile.bits p)).2+
    (Reader.file (Reader.universalNameRead p.size) ((file (Reader.universalNames p.size)).bits q)).2+
    3*p.size+w.reads+w.writes+w.queries+(result e p q).length+1

theorem actions_bound {K:Type} [Zero K] [One K] (e:Constants K) (p:Source) (q:Reply p) :
    actions e p q≤75*(sourceLength p+1)^2+159*(oldLength p q+1)^2+3*p.size+
      3*oldLength p q+2*q.1*(addressWidth p.inputs+2*e.budget+4)+q.1*(queryBound p+1)+1 := by
  have a:=(Reader.source_original p).2
  have b:=(Reader.arithmetic_original q).2
  have c:=write_work e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork
    (addressWidth p.inputs+1) (queryBound p) (fun _=>le_rfl) p.pin_work q.2.1
  have d:=written e (targetNames p) (Reader.universalNames p.size) p.actualPin p.pinWork q.2.1
  have out:=result_length e p q
  have extra:addressWidth p.inputs+1+2*e.budget+3=addressWidth p.inputs+2*e.budget+4:=by omega
  rw [extra] at c
  have old:(BitStream.program (record (Reader.universalNames p.size)) q.1).size q.2.1≤oldLength p q:=by
    unfold oldLength;rw [Codec.bit_length]
    change _≤2*addressWidth (q.1+1)+1+(_+addressWidth q.1);omega
  change _+_+_+_+_+_+_+1≤_
  change _≤75*(sourceLength p+1)^2 at a
  change _≤159*(oldLength p q+1)^2 at b
  rw [d.2.2.1]
  rw [show 2*q.1*(addressWidth p.inputs+2*e.budget+4)=2*(q.1*(addressWidth p.inputs+2*e.budget+4)) by ring]
  omega

theorem clog_linear (n:ℕ) : addressWidth n≤n := by
  unfold addressWidth
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt (Nat.lt_two_pow_self))

/-- Uniform polynomial overhead in the two actual file lengths. The
constant depends only on the fixed encodings of zero and one. -/
theorem polynomial_overhead {K:Type} [Zero K] [One K] (e:Constants K) :
    Small (fun z:Σp,Reply p=>sourceLength z.1+oldLength z.1 z.2)
      (fun z=>actions e z.1 z.2) := by
  let N:=fun z:Σp,Reply p=>sourceLength z.1+oldLength z.1 z.2
  have hs:Small N (fun z=>sourceLength z.1):=(Small.same N).of_le (fun _=>Nat.le_add_right _ _)
  have ho:Small N (fun z=>oldLength z.1 z.2):=(Small.same N).of_le (fun _=>Nat.le_add_left _ _)
  have sz:Small N (fun z=>z.1.size):=hs.of_le (fun z=>source_lower z.1)
  have inp:Small N (fun z=>z.1.inputs):=sz.of_le (fun z=>by unfold Source.size;omega)
  have gates:Small N (fun z=>z.2.1):=ho.of_le (fun z=>file_lower _ z.2)
  have cw:Small N (fun z=>addressWidth z.1.inputs):=inp.of_le (fun z=>clog_linear _)
  have ww:Small N (fun z=>UniversalCodec.width z.1.size):=
    (((Small.const N 2).add sz).add (sz.mul sz)).of_le (fun z=>by
      change addressWidth (2+z.1.size+z.1.size^2)≤2+z.1.size+z.1.size*z.1.size
      rw [←pow_two]
      exact clog_linear _)
  have qb:Small N (fun z=>queryBound z.1):=
    (((sz.add ((Small.const N 40).mul (ww.mul ww))).add ((Small.const N 80).mul ww)).add (Small.const N 11)).of_le
      (fun z=>by unfold queryBound;rw [pow_two])
  have extra:Small N (fun z=>addressWidth z.1.inputs+2*e.budget+4):=
    (cw.add (Small.const N (2*e.budget))).add (Small.const N 4)
  have cap:Small N (fun z=>75*(sourceLength z.1+1)^2+159*(oldLength z.1 z.2+1)^2+3*z.1.size+
      3*oldLength z.1 z.2+2*z.2.1*(addressWidth z.1.inputs+2*e.budget+4)+z.2.1*(queryBound z.1+1)+1):=
    ((((((hs.polynomial 75 2).add (ho.polynomial 159 2)).add ((Small.const N 3).mul sz)).add
      ((Small.const N 3).mul ho)).add (((Small.const N 2).mul gates).mul extra)).add
      (gates.mul (qb.add (Small.const N 1)))).add (Small.const N 1)
  exact cap.of_le (fun z=>actions_bound e z.1 z.2)
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.result_polynomial
#print axioms Paper7.UniversalPhysical.polynomial_overhead
