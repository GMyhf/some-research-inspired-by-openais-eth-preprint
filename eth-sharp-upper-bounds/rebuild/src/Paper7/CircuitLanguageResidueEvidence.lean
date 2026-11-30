import Paper7.CircuitLanguageResidueSpelling
import Paper7.CircuitLanguageResidueSearch

/-! On every raw pair, the actual Boolean search accepts precisely the
original residue-language certificate predicate, with arbitrary tail. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueEvidence
open ReductionLanguages ResiduePositions ResidueSegments ResidueSpelling

def Good (V : Verifier) (u : Bundle s w):Prop:=
  FiniteThreshold.number u.a=s.n ∧ 1<FiniteThreshold.number u.b ∧ FiniteThreshold.number u.r<FiniteThreshold.number u.b ∧
    FiniteThreshold.number u.b*FiniteThreshold.number u.z+FiniteThreshold.number u.r=FiniteThreshold.number u.y ∧
    Accepts V.decider (pair ⟨s.n,u.y⟩ u.cert)

theorem bits (V : Verifier) (s : Shape ℕ) (w t : ℕ) (raw : ℤ→Bool) :
    ResidueCandidate.bits V s w raw=true ↔ ResidueHeaders.flag raw s w=true ∧ Good V (grab raw s w t):=by
  simp only [ResidueCandidate.bits,ResidueCandidate.arithmeticBit,Bool.and_eq_true,decide_eq_true_eq,ResidueInner.answer_iff,
    Good,grab,ResidueSlices.number]
  tauto

theorem valid (V : Verifier) (c e k : ℕ) (s : Shape ℕ) (N t : ℕ) (raw : ℤ→Bool) :
    let w:=c*(s.n+1)^e
    ResidueCandidate.valid V c e k s N raw=true ↔ (at_ s w).end_≤N ∧ s.n≤s.d^k ∧
      ResidueHeaders.flag raw s w=true ∧ Good V (grab raw s w t):=by
  dsimp only [ResidueCandidate.valid]
  split
  · rename_i h;rw [bits V s _ t raw];tauto
  · rename_i h;simp only [Bool.false_eq_true,false_iff];tauto

theorem number_of (f : Fin n→Bool) : ResidueGrammar.value (List.ofFn f)=FiniteThreshold.number f:=
  congrArg (fun x:Input=>FiniteThreshold.number x.2) (Fields.word_bits ⟨n,f⟩)

theorem bounded (s : Shape ℕ) (w N : ℕ) (fits : (at_ s w).end_≤N):ResidueSearch.bounded s N:=by
  dsimp only [at_,positions] at fits
  unfold ResidueSearch.bounded;omega

theorem exact_ (V : Verifier) (c e k : ℕ) (q aux : List Bool):
    let N:=(bytes q aux).length
    ResidueSearch.value V c e k (tape q aux) N ResidueSearch.axes (ResidueSearch.initial 0)=true ↔
      ResidueWitness.evidence V c e k q aux:=by
  let N:=(bytes q aux).length
  let raw:=tape q aux
  change ResidueSearch.value V c e k raw N _ _=true ↔ _
  rw [ResidueSearch.some_iff]
  constructor
  · rintro ⟨s,_,hit⟩
    let w:=c*(s.n+1)^e
    let t:=N-(at_ s w).end_
    let u:=grab raw s w t
    obtain ⟨cap,guard,head_,g⟩:=(valid V c e k s N t raw).mp hit
    change (at_ s w).end_≤N at cap
    have len : u.tail.length=t:=NativeBinary.view_length .. 
    have same : bytes q aux=bytes u.query u.proof_:=by
      apply (occurs q aux s w u).mpr
      refine ⟨?_,head_,?_⟩
      · rw [len];change N=(at_ s w).end_+(N-(at_ s w).end_);omega
      · rw [len]
    obtain ⟨Q,A⟩:=injective _ _ _ _ same
    obtain ⟨nval,proper,lt,eq,accepts⟩:=g
    refine ⟨s.d,List.ofFn u.a,List.ofFn u.b,List.ofFn u.r,s.n,u.y,u.z,u.cert,u.tail,Q,?_,guard,?_,?_,A,?_,accepts⟩
    · exact (number_of _).trans nval
    · simpa only [number_of] using proper
    · simpa only [number_of] using lt
    · simpa only [number_of] using eq
  · rintro ⟨d,A,B,R,n,y,z,f,tail,Q,nval,guard,proper,lt,Y,eq,accepts⟩
    let s:Shape ℕ:=⟨d,A.length,B.length,R.length,n⟩
    let w:=c*(s.n+1)^e
    let u:Bundle s w:=⟨A.get,B.get,R.get,y,z,f,tail⟩
    have spelling : q=u.query:=by simpa only [Bundle.query,u,s,List.ofFn_get] using Q
    have same : bytes q aux=bytes u.query u.proof_:=by rw [spelling];exact congrArg (bytes u.query) Y
    obtain ⟨len,head_,read_⟩:=(occurs q aux s w u).mp same
    have cap : (at_ s w).end_≤N:=by change (at_ s w).end_≤(bytes q aux).length;rw [len];omega
    refine ⟨s,bounded s w N cap,(valid V c e k s N u.tail.length raw).mpr ⟨cap,guard,head_,?_⟩⟩
    change Good V (grab (tape q aux) s w u.tail.length)
    rw [read_]
    exact ⟨nval,proper,lt,eq,accepts⟩

end Paper7.CircuitLanguages.Preparation.ResidueEvidence
#print axioms Paper7.CircuitLanguages.Preparation.ResidueEvidence.exact_

