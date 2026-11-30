import Paper7.SynthesisCanonicalPredicate
import Paper7.NativeValueOrdinaryCounting
import Paper7.AlgebraBridgeOrdinaryFinite

/-! A single physical #P function counts unrooted selected-arc cycles
of every nonempty input matrix. Missing arcs have a uniquely fixed zero
witness bit. No permutation ordering or cyclic choice of root is guessed. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.SharpMembership
open Synthesis Synthesis.CanonicalDecision HamiltonianWitness HamiltonianFamily PermanentEncoding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages NativeValueOracle MainUniform MainUniform.Numbers
open PermissionBridgeOrdinary
open scoped Classical
structure Host where
  graph:GraphFile
  positive:0<graph.n
namespace Host
def raw (p:Host):Files.Word:=p.graph.raw
def slots (p:Host):ℕ:=p.graph.n*p.graph.n
def root (p:Host):Fin p.graph.n:=⟨0,p.positive⟩
def material (p:Host) (x:Fin p.slots→Bool):Fin p.graph.n→Fin p.graph.n→Bool:=
  fun i j=>x (finProdFinEquiv (i,j))
def pad (p:Host) (z:Edge p.graph.edge→Bool) (i:Fin p.slots):Bool:=
  CanonicalDecision.Input.matrix p.graph.edge z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
def clean (p:Host) (x:Fin p.slots→Bool):Prop:=∀i,x i=true→p.graph.cells i=true
def signs (p:Host) (x:Fin p.slots→Bool):Edge p.graph.edge→Bool:=castSign p.graph.edge (p.material x)
theorem pad_signs (p:Host) (z:Edge p.graph.edge→Bool):p.signs (p.pad z)=z:=by
  funext e;rcases e with ⟨⟨i,j⟩,edge⟩
  simp [signs,castSign,material,pad,CanonicalDecision.Input.matrix,edge]
theorem clean_pad (p:Host) (z:Edge p.graph.edge→Bool):p.clean (p.pad z):=by
  intro i;unfold pad CanonicalDecision.Input.matrix GraphFile.cells
  split_ifs with h
  · exact fun _=>h
  · exact fun bad=>bad.elim
theorem clean_exact (p:Host) (x:Fin p.slots→Bool) (inside:p.clean x):p.pad (p.signs x)=x:=by
  funext i
  unfold pad CanonicalDecision.Input.matrix
  split_ifs with edge
  · change x (finProdFinEquiv (finProdFinEquiv.symm i))=x i;rw [Equiv.apply_symm_apply]
  · cases b:x i
    · rfl
    · exact (edge (inside i b)).elim

def take (p:Host) (x:Fin p.slots→Bool):Bool:=decide (p.clean x) && (CanonicalCycle.verifier p.graph.edge p.root).eval (p.signs x)
def Cycles (p:Host):=CycleSet (src p.graph.edge) (dst p.graph.edge)
theorem good (p:Host) (z:Edge p.graph.edge→Bool):
    (CanonicalCycle.verifier p.graph.edge p.root).eval z=true ↔ ∃u:p.Cycles,u.val.val=z:=by
  rw [CanonicalCycle.verifier_iff,member_iff]
  exact exists_congr (fun u=>selected_injective.eq_iff)

def selectedCycle (p:Host):{x:Fin p.slots→Bool//p.take x=true}≃p.Cycles:=by
  let F:=fun x:{x:Fin p.slots→Bool//p.take x=true}=>
    ((p.good (p.signs x.val)).mp (Bool.and_eq_true_iff.mp x.property).2).choose
  have spec (x:{x:Fin p.slots→Bool//p.take x=true}):(F x).val.val=p.signs x.val:=
    ((p.good (p.signs x.val)).mp (Bool.and_eq_true_iff.mp x.property).2).choose_spec
  let R:=fun u:p.Cycles=>(⟨p.pad u.val.val,by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (p.clean_pad _),(p.good _).mpr ⟨u,(p.pad_signs _).symm⟩⟩⟩:{x:Fin p.slots→Bool//p.take x=true})
  refine ⟨F,R,?_,?_⟩
  · intro x;apply Subtype.ext;change p.pad (F x).val.val=x.val;rw [spec];exact p.clean_exact _ (of_decide_eq_true (Bool.and_eq_true_iff.mp x.property).1)
  · intro u;apply Subtype.ext;apply Subtype.ext
    exact (spec (R u)).trans (p.pad_signs _)
end Host
end Paper7.DegreeThreeHamiltonian.SharpMembership
#print axioms Paper7.DegreeThreeHamiltonian.SharpMembership.Host.selectedCycle
