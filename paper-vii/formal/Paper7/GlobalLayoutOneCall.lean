import Paper7.GlobalLayoutReadout
import Paper7.AlgebraSourceCNFGraph
import Paper7.GlobalParityOriginalPermissionFile
import Paper7.NativeValueCNFRootReduction

/-! A verifier is printed as a counted circuit, as its ordinary clauses,
and then as the immutable permission signs. One legal reply on that same
ordinary Hamiltonian instance gives the original witness count. -/
noncomputable section
namespace Paper7.GlobalLayout.OneCall
open GlobalLayout.Relation NativeNetwork NativeOrder DefinitionalCNF SourceFormula SourceHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionRightDeclaredFile
open GlobalParityOriginalPermissionFile NativeValueOracle NativeDfsControl.Files
open scoped Polynomial Classical

variable {B V W:Type} [CommRing B] [Fintype V] [Fintype W] [DecidableEq W]
def hostNet (F:CNF V) (row:Nodes F→W) (col:CNFCloning.Position F→W) (H:ℕ):Net B:=
  combined (sideOwner F) row col H (physicalTable F (fun _ _=>(1:B)))
theorem host_count (F:CNF V) (row:Nodes F→W) (col:CNFCloning.Position F→W) (H:ℕ):
    contraction (hostNet (B:=B) F row col H)=(Nat.card (OrdinaryPermissions.model F):B):=by
  rw [hostNet,padded_formula];simp [OrdinaryPermissions.model,Nat.card_eq_fintype_card]

variable {f:TruncatedProbeMenu.Base[X]} (hf:f.Monic) (hd:0<f.natDegree) {ell p:ℕ}
theorem permission (I:Instance) (row:Nodes (core I)→W) (col:CNFCloning.Position (core I)→W) (H:ℕ)
    (z:Reply (Coeff f ell) (hostNet (core I) row col H) p) (legal:Legal (numericOrder hf hd ell) p z)
    (he:0<ell) (room:Nat.card {u//Holds I.f u}<2^(p+1)):
    countAnswer hf hd z=Nat.card {u//Holds I.f u}:=by
  apply exact_count hf hd he z legal _ _ room
  rw [host_count,counted]

variable (Vf:Verifier) (c d:ℕ) (hp:0<c)
def request (x:Input):=CNFRoot.standard Vf c d hp x
noncomputable def address (x:Input):Input:=physical (request Vf c d hp x)
attribute [local irreducible] CNFRoot.standard
theorem request_source (x:Input):(request Vf c d hp x).source=Fields.word (CNFPad.raw (CNFRoot.job Vf c d hp x)):=by unfold request PermissionRightDeclaredFile.Instance.source CNFPad.raw CNFRoot.job;rfl
set_option maxHeartbeats 1700000 in
theorem forms:PermissionFixedPhysicalMap.Computed id (address Vf c d hp):=by
  let I:=request Vf c d hp
  have block (x:Input):(I x).Bounded:=by
    unfold I request CNFRoot.standard
    apply GlobalParityNamedRequest.bound
  have pre:PermissionFixedPhysicalMap.Computed id (fun x=>(I x).source):=by
    obtain ⟨M,o,F,A,e,clk,ok⟩:=CNFRoot.formed Vf c d hp
    apply PermissionFixedPhysicalMap.from_total _ _ M o F A e clk
    intro x;have eq:=ok x;rw [Fields.word_bits] at eq
    change F x=(request Vf c d hp x).source;rw [request_source];exact eq
  apply PermissionFixedPhysicalMap.compose pre
  obtain ⟨M,o,A,e,exec_⟩:=physical_map.2
  exact ⟨M,o,A,e,fun x=>exec_ ⟨I x,block x⟩⟩

theorem witness (x:Input):Nat.card {z//Holds (request Vf c d hp x).f z}=ReductionLanguages.paths Vf c d x:=by
  unfold request CNFRoot.standard;rw [GlobalParityNamedRequest.counted]
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  exact CountCompiler.ExactWidth.truth Vf x (CountCompiler.witnessCount c d x.1) y

theorem one (x:Input) (row:Nodes (core (request Vf c d hp x))→W)
    (col:CNFCloning.Position (core (request Vf c d hp x))→W) (H:ℕ)
    (z:Reply (Coeff f ell) (hostNet (core (request Vf c d hp x)) row col H) (CountCompiler.witnessCount c d x.1))
    (legal:Legal (numericOrder hf hd ell) _ z) (he:0<ell):
    countAnswer hf hd z=ReductionLanguages.paths Vf c d x:=by
  rw [←witness Vf c d hp x]
  apply permission hf hd _ _ _ _ z legal he
  rw [witness]
  have bound:ReductionLanguages.paths Vf c d x≤2^(CountCompiler.witnessCount c d x.1):=by
    unfold ReductionLanguages.paths
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [CountCompiler.witnessCount])
  have pos:=Nat.two_pow_pos (CountCompiler.witnessCount c d x.1)
  rw [pow_succ];omega
end Paper7.GlobalLayout.OneCall
#print axioms Paper7.GlobalLayout.OneCall.forms
#print axioms Paper7.GlobalLayout.OneCall.one
