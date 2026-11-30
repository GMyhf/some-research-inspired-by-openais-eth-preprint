import Paper7.CircuitBlocksD2MonomialPrinter
import Paper7.CircuitBlocksD2OriginalInteger
import Paper7.NativeDfsRootBaseRing

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open MainReconstruction NativeDfsLeaf PermissionCoordinateInput PermissionJetRingRegisters NativeBinary
open NativeIntegerMonomial FinitePrecision Polynomial
open scoped Polynomial BigOperators

def coefficient (p q:ℕ) (z:ℤ) (j:ℕ):Word p:=if 0<residue q z ∧ j=exponent q z then 1 else 0

theorem word_window (m:ℤ→Bool) (n p:ℕ) (f:ℕ→Word p) (cells:∀i<n,view m (p*i) p=encode p (f i)):
    view m 0 (n*p)=words p n f:=by
  induction n with
  | zero=>rw [Nat.zero_mul];rfl
  | succ n ih=>
    rw [Nat.succ_mul,view_append,Nat.zero_add,ih (fun i hi=>cells i (Nat.lt_succ_of_lt hi))]
    rw [Nat.mul_comm n p,cells n (Nat.lt_succ_self _)]
    simp only [words,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem tensor_words (p ell q:ℕ) (z:ℤ):tensor p ell 1 q z=words p ell (coefficient p q z):=by
  let f:TruncatedProbeMenu.Base[X]:=X
  have degree_:f.natDegree=0+1:=Polynomial.natDegree_X
  let m:=memory (tensor p ell 1 q z)
  have length_:(tensor p ell 1 q z).length=ell*p:=by simp [tensor,Nat.mul_comm]
  have cells (i:ℕ) (hi:i<ell):view m (p*i) p=encode p (coefficient p q z i):=by
    let r:Fin ell:=⟨i,hi⟩
    have h:=tensor_coordinates f Polynomial.monic_X degree_ p ell q z r 0
    rw [local_coordinate f Polynomial.monic_X degree_] at h
    simpa only [show 0+1=1 from rfl,Fin.val_zero,Nat.add_zero,Nat.mul_one,and_true,coefficient,r] using h
  rw [←word_window m ell p _ cells,←length_]
  exact (memory_view _).symm

theorem root_input (p ell q:ℕ) (z:ℤ) (fits:0<residue q z→exponent q z<ell):
    RootWord.input p ell (coefficient p q z)=takeJet ell (localPolynomial (Word p) q z):=by
  unfold RootWord.input
  apply congrArg (takeJet ell)
  classical
  by_cases live:0<residue q z
  · let a:Fin ell:=⟨exponent q z,fits live⟩
    have selected (i:Fin ell):coefficient p q z i.val=if i=a then 1 else 0:=by
      simp only [coefficient,live,true_and];exact if_congr (show i.val=a.val ↔ i=a from Fin.val_inj) rfl rfl
    rw [localPolynomial,if_pos live,JetEntrances.representative]
    calc
      _ = ∑i:Fin ell,if i=a then (monomial i.val (1:Word p)) else 0:=by
        apply Finset.sum_congr rfl;intro i _;rw [selected i];split <;>simp
      _ = X^exponent q z:=by simp [a,Polynomial.monomial_one_right_eq_X_pow]
  · rw [localPolynomial,if_neg live,JetEntrances.representative]
    simp [coefficient,live]

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.tensor_words
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.root_input
