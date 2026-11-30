import Paper7.NativeValueCNFRootReduction

/-! Directly print the verifier's named gate clauses and the directed
implication cycles on their copies. Every declared witness has a name in
the serialized CNF. Each accepting witness has a unique model extension. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.VerifierClones
open DefinitionalCNF CNFCloning GlobalParityNamedRequest PermissionFixedNamedCNF
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
open scoped Classical

private theorem name_count (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):0<(CountCompiler.circuit V c d x).inputs:=by
  rw [(CountCompiler.exact V c d x).1]
  exact Nat.mul_pos live (pow_pos (Nat.succ_pos _) _)

private theorem clone_degree {n:ℕ} (C:Circuit (Fin n)) (hn:0<n) (i:Fin (GlobalParityNamedRequest.ready C hn).vars):
    2≤Fintype.card (Fiber (GlobalParityNamedRequest.ready C hn).f i) ∧ Fintype.card (Fiber (GlobalParityNamedRequest.ready C hn).f i)≤3:=by
  rw [NormalBarrier.CircuitOrdinary.occurrences_card]
  exact PermissionFixedPhaseDegree.numeric_degree (PermissionFixedNamedCNF.core C hn [] (by simp)) i

private theorem gate_count (V:Verifier) (c d:ℕ) (x:Input):
    Nat.card {y//(FixedDensity.named V c d x).eval y=true}=paths V c d x:=by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro y
  exact ExactWidth.truth V x (witnessCount c d x.1) y

attribute [local irreducible] GlobalParityNamedRequest.ready FixedDensity.named CountCompiler.circuit PermissionIndexedFile.write
set_option maxHeartbeats 1400000

theorem measured (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):
    (CNFRoot.job V c d live x).n≤(CNFPad.raw (CNFRoot.job V c d live x)).length:=
  GlobalParityNamedRequest.bound (FixedDensity.named V c d x) (name_count V c d live x)

theorem occurrences (V:Verifier) (c d:ℕ) (live:0<c) (x:Input) (i:Fin (CNFRoot.job V c d live x).n):
    2≤Fintype.card (Fiber (CNFRoot.job V c d live x).F i) ∧ Fintype.card (Fiber (CNFRoot.job V c d live x).F i)≤3:=
  clone_degree (FixedDensity.named V c d x) (name_count V c d live x) i

theorem counted (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):
    Nat.card (OrdinaryPermissions.model (CNFRoot.job V c d live x).F)=paths V c d x:=by
  exact (GlobalParityNamedRequest.counted (FixedDensity.named V c d x) (name_count V c d live x)).trans
    (gate_count V c d x)

theorem written (V:Verifier) (c d:ℕ) (live:0<c):Prints Fields.bits (fun x=>CNFPad.raw (CNFRoot.job V c d live x)):=
  CNFRoot.formed V c d live

#print axioms measured
#print axioms occurrences
#print axioms counted
#print axioms written
end Paper7.OrdinaryMenuPublic.VerifierClones
