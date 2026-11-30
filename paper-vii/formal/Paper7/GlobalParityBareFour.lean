import Paper7.GlobalParityTrialPlan

/-! Four ordinary precomputations start on exactly the same bare pair:
the public input plus its four pairs of fair words. They measure the
original length, recompute the private bound and the least dyadic
field width, and print the full genuine permission requests. -/
noncomputable section
namespace Paper7.GlobalParityBareFour
open GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes GlobalParityTrialHeader GlobalParityTrialPlan
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open scoped Classical
structure Input_ (c e:ℕ) where
  public_:Input
  draw:Fin 4→RawPair (trialLevel (c*(public_.1+1)^e))
  extra:List Bool
def raw (I:Input_ c e):=Fields.word (file I.public_ I.draw I.extra)
def sample (t:Fin 4) (I:Input_ c e):SampleInput:=here I.public_ (c*(I.public_.1+1)^e) (I.draw t)
def limit:Term 1:=((.var 0):Term 1).plus (.constant 1)
theorem selected (c e:ℕ) (t:Fin 4) (I:Input_ c e):
    let bs:=file I.public_ I.draw I.extra;let v:=fun _:Fin 1=>bs.length
    text_ (bs.length+1) (memory bs) (bs.length+1) (plan c e t) v=Fields.bits (src (sample t I)):=by
  let x:=I.public_;let a:=x.1;let w:=c*(a+1)^e;let i:=trialLevel w;let h:=width i
  let bs:=file x I.draw I.extra;let L:=bs.length;let v:=fun _:Fin 1=>L;let m:=memory bs
  obtain ⟨n,header,_,_⟩:=layout x I.draw I.extra t
  change L=2*a+1+8*h+I.extra.length at n
  change text_ (L+1) m (L+1) (plan c e t) v=_
  rw [plan,selected_ _ _ _ _ _ a _ (by omega) (by
    intro j hj
    rw [first_ _ _ _ _ _ (by change L≤L+1;omega),header]
    change j<L ∧ j=x.1 ↔ j=a
    constructor
    · exact And.right
    · rintro rfl;omega)]
  rw [selected_ _ _ _ _ _ h _ (by omega) (by
    intro j _
    rw [GlobalParityTrialHeader.chosen,budget_]
    rfl)]
  exact body_ c e x t I.draw I.extra
theorem prepare (c e:ℕ) (t:Fin 4):Computed (raw (c:=c) (e:=e)) (fun I=>src (sample t I)):=by
  obtain ⟨D,o,f,C,d,run_,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty (plan c e t) limit limit
  apply from_total _ _ D o f C d run_;intro I
  have val_:=out (raw I) (Nat.zero_lt_succ _)
  rw [←Fields.word_bits (f (raw I)),←Fields.word_bits (src (sample t I))]
  apply congrArg Fields.word
  unfold raw at val_;simp only [Fields.bits_word,Family.rows,rows] at val_
  exact val_.trans (selected c e t I)
theorem requested (V:Verifier) (c e:ℕ):∃q:Fin 4→Input_ c e→Input,
    (∀t,Computed raw (q t)) ∧ ∀t I,GlobalParityWholeRequest.Answers (q t I)
      (GlobalParityFourTrials.answer (S V I.public_ (c*(I.public_.1+1)^e)) (GlobalParityRawSamples.sampleEquiv _ (I.draw t))).val:=by
  obtain ⟨f,⟨D,o,K,d,m⟩,ans⟩:=queried V
  exact ⟨fun t I=>f (sample t I),fun t=>compose (prepare c e t) ⟨D,o,K,d,fun I=>m (sample t I)⟩,fun t I=>ans (sample t I)⟩
#print axioms requested
end Paper7.GlobalParityBareFour
end
