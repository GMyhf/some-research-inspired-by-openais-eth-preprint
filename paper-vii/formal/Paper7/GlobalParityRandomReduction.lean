import Paper7.GlobalParityFairWords

/-! A verifier's complete deterministic-tower randomized reduction
uses four original-address requests on a single ordinary input and a
flat file of fair bits. Width computation, ordinary preprocessing,
the one-sided error and the number of possible draws share one seed. -/
noncomputable section
namespace Paper7.GlobalParityRandomReduction
open GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes GlobalParityBareFour GlobalParityFairWords
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized Counter ReductionLanguages PermissionFixedPhysicalMap
open scoped Classical
local instance (i:ℕ):Fintype (RawPair i):=inferInstanceAs (Fintype ((Fin (width i)→Bool)×(Fin (width i)→Bool)))
def level_ (c e:ℕ) (x:Input):=trialLevel (c*(x.1+1)^e)
def coins (c e:ℕ) (x:Input):=8*width (level_ c e x)
abbrev Tape (c e:ℕ):=Σx:Input,Fin (coins c e x)→Bool
def bare (s:Tape c e):=Fields.word (Tagged.pairWord (Fields.bits s.1) (List.ofFn s.2))
def as_ (s:Tape c e):Input_ c e:=⟨s.1,(equivalence _).symm s.2,[]⟩
def answer (V:Verifier) (s:Tape c e) (t:Fin 4):=GlobalParityFourTrials.answer (S V s.1 (c*(s.1.1+1)^e))
    (GlobalParityRawSamples.sampleEquiv _ ((as_ s).draw t))
def fail (V:Verifier) (c e:ℕ) (x:Input) (r:Fin (coins c e x)→Bool):Prop:=∀t,answer V (⟨x,r⟩:Tape c e) t=0
theorem only_ (V:Verifier) (c e:ℕ) (x:Input) (sat:∃u:Fin (c*(x.1+1)^e)→Bool,Accepts V.decider (pair x u)):
    2*Fintype.card {r:Fin (coins c e x)→Bool//fail V c e x r}<2^(coins c e x):=by
  let i:=level_ c e x;let w:=c*(x.1+1)^e;let eq:=equivalence i
  let p:{r:Fin 4→RawPair i//Miss V x w r}≃{r:Fin (coins c e x)→Bool//fail V c e x r}:=
    Equiv.subtypeEquiv eq (by intro r;change (∀t,_)↔∀t,GlobalParityFourTrials.answer _ (GlobalParityRawSamples.sampleEquiv _ ((eq.symm (eq r)) t))=0;rw [Equiv.symm_apply_apply];rfl)
  rw [←Fintype.card_congr p];change _<2^(8*width i);rw [←space i];exact many V x w sat
theorem original (V:Verifier) (c e:ℕ):
    Computed (fun x:Input=>x) (fun x=>Fields.word (List.replicate (coins c e x) true)) ∧
    (∀x:Input,coins c e x<16*(c*(x.1+1)^e+1)) ∧
    ∃q:Fin 4→Tape c e→Input,(∀t,Computed bare (q t)) ∧
      (∀t s,GlobalParityWholeRequest.Answers (q t s) (answer V s t).val) ∧
      (∀x:Input,(¬∃u:Fin (c*(x.1+1)^e)→Bool,Accepts V.decider (pair x u))→∀r t,answer V (⟨x,r⟩:Tape c e) t=0) ∧
      ∀x:Input,(∃u:Fin (c*(x.1+1)^e)→Bool,Accepts V.decider (pair x u))→
        2*Fintype.card {r:Fin (coins c e x)→Bool//fail V c e x r}<2^(coins c e x):=by
  obtain ⟨q,pr,ans⟩:=GlobalParityBareFour.requested V c e
  refine ⟨GlobalParityDrawBudget.measured c e,?_,fun t s=>q t (as_ s),?_,fun t s=>ans t (as_ s),?_,only_ V c e⟩
  · intro x;have h:width (level_ c e x)<2*(c*(x.1+1)^e+1):=(widths _ (Nat.succ_pos _)).2;unfold coins;omega
  · intro t;obtain ⟨M,o,C,d,prog⟩:=pr t;refine ⟨M,o,C,d,?_⟩;intro s
    have same:raw (as_ s)=bare s:=congrArg Fields.word (printed s.1 s.2)
    rw [←same];exact prog _
  · intro x empty_ r t;exact all_zero V x _ empty_ _
#print axioms original
end Paper7.GlobalParityRandomReduction
end
