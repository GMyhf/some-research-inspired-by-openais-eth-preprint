import Paper7.GlobalParityFilteredRequest
import Paper7.GlobalParityRawSamples

/-! The lowest bit of the physically constructed request is the
specific random linear evaluation of the original witness polynomial,
including empty supports, empty words, and arbitrary multiplicities. -/
noncomputable section
namespace Paper7.GlobalParityActualSamples
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords GlobalParityTowerPower
open GlobalParityFilteredRequest GlobalParityRawSamples GlobalParityFourTrials GlobalParityDualSampling
open PermissionFixedPhysicalMap QuadraticVerifier.RankReduction.Tape NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators
def support (p:(Fin n→Bool)→Bool):Finset (Fin (2^n)):=Finset.univ.filter (fun i=>p ((FiniteThreshold.wordEquiv n).symm i))
theorem actual (V:Family k) (args:Fin k→Term d) (N y:Term d) {M P:Term d} (I:Datum M P):
    filteredCount V args N y I=GlobalParityCoordinates.count_ (support (accept V args N y I)) (fun j=>dual I.level I.mask (I.point^j.val)):=by
  let p:=accept V args N y I;let e:=FiniteThreshold.wordEquiv (N.eval I.v)
  let b:=dual I.level I.mask
  let S:=support p;let f:=fun j:Fin (2^(N.eval I.v))=>b (I.point^j.val)
  let T:=S.filter (fun j=>f j=1)
  have equiv_:{x:Fin (N.eval I.v)→Bool//(bit (b (I.point^exponent (List.ofFn x).reverse)) && p x)=true}≃{j//j∈T}:=by
    apply Equiv.subtypeEquiv e;intro x
    have index_: (e x).val=FiniteThreshold.number x:=rfl
    simp only [T,S,Finset.mem_filter,support,Finset.mem_univ,true_and,show (FiniteThreshold.wordEquiv (N.eval I.v)).symm (e x)=x from e.symm_apply_apply x,
      Bool.and_eq_true_iff,QuadraticVerifier.RankReduction.Tape.bit,decide_eq_true_eq,f,index_,spelling]
    exact and_comm
  exact (Nat.card_congr equiv_).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe];rfl)
def Public (M P:Term d):=Datum M P
def paired {M P:Term d} (I:Datum M P) (s:GlobalParityFourTrials.Sample (tower I.level).K):Datum M P:=
  {I with point:=s.1,mask:=maskOf I.level s.2}
theorem same_support (V:Family k) (args:Fin k→Term d) (N y:Term d) {M P:Term d} (I:Datum M P) (s:Sample (tower I.level).K):
    support (accept V args N y (paired I s))=support (accept V args N y I):=rfl
theorem parity (V:Family k) (args:Fin k→Term d) (N y:Term d) {M P:Term d} (I:Datum M P) (s:Sample (tower I.level).K):
    (filteredCount V args N y (paired I s):GlobalParityCoordinates.F)=answer (support (accept V args N y I)) s:=by
  rw [actual,same_support]
  simp only [paired,functional];rfl
theorem uniform (V:Family k) (args:Fin k→Term d) (hk:d≤123) (M P N y:Term d):
    ∃q:Datum M P→Input,Computed (sourceFile hk) q ∧
    ∀(I:Datum M P) (s:Sample (tower I.level).K),GlobalParityWholeRequest.Answers (q (paired I s))
      (answer (support (accept V args N y I)) s).val:=by
  obtain ⟨q,run_,yes⟩:=GlobalParityFilteredRequest.original V args hk M P N y
  refine ⟨q,run_,?_⟩;intro I s;obtain ⟨n,F,sm,th,record,lower⟩:=yes (paired I s)
  refine ⟨n,F,sm,th,record,?_⟩;intro pol depth p H dt
  have eq:=congrArg ZMod.val (parity V args N y I s)
  rw [ZMod.val_natCast] at eq
  exact (lower pol depth p H dt).trans (eq.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm)
#print axioms uniform
end Paper7.GlobalParityActualSamples
end
