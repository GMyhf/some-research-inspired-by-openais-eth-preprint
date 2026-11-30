import Paper7.NormalBarrierTracePhysicalHidden
/-! With no independent quotient coordinate, one original assignment decides
the promise. The evaluator is run once; postprocessing rereads its output. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ZeroRank
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape TraceSlices
structure Job where
  w:ℕ
  C:Circuit (Fin w)
def code (a:Job):=ExplicitFile.word a.C
def source (a:Job):=Files.pair (code a) (tally 0)
def zero (a:Job):Fin a.w→Bool:=fun _=>false
def value (a:Job):=a.C.eval (zero a)
def amount (a:Job):ℕ:=if value a then 2^a.w else 0
def answer (a:Job):=Files.pair [value a] (mask (a.w+1) (amount a))
def predicate (a:Job) (v:X a.w):=a.C.eval (fun i=>bit (v i))
theorem width_file:Prints source (fun a=>tally a.w):=
  (fst_ code (fun _:Job=>tally 0)).then_ (unaryHead Job.w (fun a=>Code.write a.C))
theorem single_query:Prints source (fun a=>[value a]):=by
  have zeros:Prints source (fun a=>List.ofFn (zero a)):=by
    apply (Slice.zeros width_file).congr;intro a
    rw [mask,NativeBinary.low_zero];exact (List.ofFn_const a.w false).symm
  exact ((fst_ code (fun _:Job=>tally 0)).both zeros).then_
    (Predicate.original.reindex (fun a:Job=>(⟨a.w,a.C,zero a⟩:Predicate.Evaluation)))
theorem big_word (w:ℕ):mask (w+1) (2^w)=List.replicate w false++[true]:=by
  rw [mask,NativeBinary.low_digits]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,Nat.testBit_two_pow]
    by_cases h:i<w
    · rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
      simp [Nat.ne_of_gt h]
    · have ii:i<w+1:=by simpa only [List.length_ofFn] using hi
      have eq:i=w:=by omega
      subst i;simp

theorem file:Prints source answer:=by
  let seen:=fun a:Job=>[value a]
  let frame:=fun a:Job=>Files.pair (seen a) (source a)
  have result:Prints frame seen:=fst_ seen source
  have width_:Prints frame (fun a=>tally a.w):=(snd_ seen source).then_ width_file
  have large:Prints frame (fun a=>mask (a.w+1) (2^a.w)):=by
    apply ((Slice.zeros width_).append (constant frame [true])).congr;intro a
    rw [big_word,mask,NativeBinary.low_zero]
  have counted:Prints frame (fun a=>mask (a.w+1) (amount a)):=by
    apply (NativeDfsLeaf.MaskFile.choose result large (Slice.zeros width_.successor)).congr
    intro a;cases b:value a <;> simp [amount,b]
  exact single_query.concurrent.then_ (result.both counted)

theorem exact_count (a:Job) (promise:∃ρ≤0,∃L:X a.w→ₗ[F]X ρ,Function.Surjective L ∧
    ∃g:X ρ→Bool,predicate a=g ∘ L):amount a=TraceSlices.accepted a.C.eval:=by
  obtain ⟨ρ,h,L,_,g,rep⟩:=promise
  have z:ρ=0:=by omega
  subst ρ
  have same (v:Fin a.w→Bool):a.C.eval v=value a:=by
    let E:=BalancedWitness.wordField a.w
    have leq:L (E v)=L (E (zero a)):=Subsingleton.elim _ _
    have left:(predicate a) (E v)=a.C.eval v:=by change a.C.eval (E.symm (E v))=_;rw [E.symm_apply_apply]
    have right:(predicate a) (E (zero a))=value a:=by change a.C.eval (E.symm (E (zero a)))=_;rw [E.symm_apply_apply];rfl
    rw [←left,←right,rep];exact congrArg g leq
  classical
  unfold TraceSlices.accepted amount
  simp only [same]
  cases value a <;> simp
theorem flat (a:Job) (promise:(∃v,predicate a v=true)→∃ρ≤0,∃L:X a.w→ₗ[F]X ρ,
    Function.Surjective L ∧ ∃y,∀v,L v=y→predicate a v=true):
    value a=true ↔ ∃v,a.C.eval v=true:=by
  constructor
  · intro yes;exact ⟨_,yes⟩
  · rintro ⟨v,yes⟩
    let E:=BalancedWitness.wordField a.w
    have at_:(predicate a) (E v)=true:=by change a.C.eval (E.symm (E v))=true;simpa using yes
    obtain ⟨ρ,le,L,_,y,inside⟩:=promise ⟨_,at_⟩
    have z:ρ=0:=by omega
    subst ρ
    have hit:=inside (E (zero a)) (Subsingleton.elim _ y)
    change a.C.eval (E.symm (E (zero a)))=true at hit
    simpa only [Equiv.symm_apply_apply] using hit
end Paper7.NormalBarrier.BinaryModulus.Physical.ZeroRank
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ZeroRank.file
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ZeroRank.exact_count
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ZeroRank.flat

