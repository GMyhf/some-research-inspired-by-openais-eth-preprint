import Paper7.GlobalParitySourceMachine
import Paper7.PermissionFixedNamedBridge
import Paper7.GlobalParityPermissionAddress

/-! Starting with any original ordinary width-three formula, the output
consists of exactly the entries of the unique-extension directed HC graph.
No model, adjacency mask, or witness-dependent vertex order is an input. -/
noncomputable section
namespace Paper7.GlobalParityCountedGraphFile
open DefinitionalCNF PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource GlobalParityHamiltonianHard
open GlobalParityHamiltonianPermission GlobalParitySourceMatrix PermanentEncoding
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open scoped Classical
def normalized (I:Instance):Instance:=⟨I.vars,PermissionRightDeclaredNames.target I.f,PermissionRightDeclaredNames.three I.f I.arity⟩
def live_ (I:Instance):{J:Instance//J.Bounded}:=⟨normalized I,PermissionFixedNamedBridge.Instance.fits _ (PermissionRightDeclaredNames.occupied I.f)⟩
def file (I:Instance):Input:=Fields.word (GlobalParitySourceMatrix.bytes (normalized I).f)
theorem source:Computed explicitSource file ∧ Computed (fun J:{I:Instance//I.Bounded}=>J.val.source) (fun J=>file J.val):=by
  obtain ⟨D,o,C,e,run_⟩:=GlobalParitySourceMachine.bare
  refine ⟨compose PermissionRightDeclaredFile.charged ?_,compose PermissionRightDeclaredFile.bare ?_⟩
  · exact ⟨D,o,C,e,fun I=>run_ (live_ I)⟩
  · exact ⟨D,o,C,e,fun J=>run_ (live_ J.val)⟩

theorem counted (I:Instance):
    let T:=table (normalized I).f;let G:=host T
    Nat.card (HamiltonianWitness.CycleSet (src G) (dst G))=Nat.card {x//Holds I.f x}:=by
  let Z:=rename (PermissionRightDeclaredNames.names I.f) I.f
  have hard:=parsimonious_count Z
  have h1:Nat.card {x//Holds Z x}=Nat.card {x//Holds (normalized I).f x}:=by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro x;exact (keeps Z x).symm
  exact hard.symm.trans (h1.trans (PermissionRightDeclaredNames.count I.f))
theorem read (I:Instance) (i j:Fin (GlobalParitySourceMatrix.dim (normalized I).f)):
    let F:=(normalized I).f;let b:=finProdFinEquiv (i,j)
    (Fields.bits (file I))[b.val]?=some (host (table F) i j):=by
  let F:=(normalized I).f;let b:Fin (dim F*dim F):=finProdFinEquiv (i,j)
  change (Fields.bits (Fields.word (GlobalParitySourceMatrix.bytes F)))[b.val]?=_
  rw [Fields.bits_word,GlobalParitySourceMatrix.bytes,List.getElem?_ofFn,dif_pos b.isLt]
  change some (bit F (finProdFinEquiv (i,j)))=_
  rw [bit,Equiv.symm_apply_apply]
#print axioms source
#print axioms counted
end Paper7.GlobalParityCountedGraphFile
end
