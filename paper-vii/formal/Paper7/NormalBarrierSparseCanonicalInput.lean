import Paper7.NormalBarrierSparseBallOriginal
import Paper7.NormalBarrierSparseRecognition

namespace Paper7.NormalBarrier.SparseBudget
open CircuitEncoding LowWeight CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl
open NormalBarrier.SparseRecognition
open CapacityPatternsFinite (volume)

def bitValue (b:Bool):ZMod 2:=if b then 1 else 0
theorem bit_read (b:Bool):decide (bitValue b≠0)=b:=by cases b <;>decide
theorem read_back (z:ZMod 2):bitValue (decide (z≠0))=z:=by fin_cases z <;>decide
def predicate (C:Circuit (Fin w)) (A:Finset (Fin w)):=bitValue (C.eval (indicator A))

theorem canonical (C:Circuit (Fin w)) (t:ℕ):SparsePhysical.promise C t↔lowTerms t (predicate C):=by
  constructor
  · rintro ⟨T,c,cap,_,fn⟩
    have eq:predicate C=anf (guarded T c):=by
      funext A;rw [opposite_eval]
      have observed:=congrFun fn Aᶜ
      change C.eval (indicator Aᶜᶜ)=decide (moment T c Aᶜ≠0) at observed
      rw [compl_compl] at observed
      rw [predicate,observed,read_back]
    rw [lowTerms,eq,DegreeRecognition.involution]
    refine (Finset.card_le_card (?_ : supportOf (guarded T c)⊆T)).trans cap
    intro A active
    by_contra absent
    exact (Finset.mem_filter.mp active).2 (if_neg absent)
  · intro cap;let F:=predicate C
    refine ⟨supportOf (anf F),anf F,cap,fun A ha=>(Finset.mem_filter.mp ha).2,?_⟩
    funext D;change C.eval (indicator Dᶜ)=decide (moment (supportOf (anf F)) (anf F) D≠0)
    rw [moment_canonical];exact (bit_read _).symm

theorem promised_file:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (t:ℕ),
    (supportOf (anf (predicate C))).card≤t→
    let W:=K*(cost C t+1)^e;let k:=min w (Nat.log 2 t)
    ∃s:ℕ,∃b:Bool,s≤volume w k*W ∧ FileCall.Returns D o (Fields.word (source C t)) (Fields.word [b]) s W ∧
      (b=true ↔ ∃x:Fin w→Bool,C.eval x=true):=by
  obtain ⟨D,o,K,e,actual⟩:=original
  refine ⟨D,o,K,e,?_⟩;intro w C t sparse
  obtain ⟨s,time_,run_⟩:=actual C t
  exact ⟨s,_,time_,run_,promised C t ((canonical C t).mpr sparse)⟩

end Paper7.NormalBarrier.SparseBudget
#print axioms Paper7.NormalBarrier.SparseBudget.canonical
#print axioms Paper7.NormalBarrier.SparseBudget.promised_file

