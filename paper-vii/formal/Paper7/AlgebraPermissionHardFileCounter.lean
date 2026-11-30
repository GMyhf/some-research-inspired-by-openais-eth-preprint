import Paper7.AlgebraPermissionFilePins
import Paper7.MatchingCircuit
import Paper7.QuadraticVerifierSelectedSamples

/-! The deterministic cubic Hamiltonian hard-singleton counter reads
the actual indexed physical file at the public positive-pin addresses.
Its program, all variable addresses and all gate references are fixed
before the independent arc pattern is given. -/
namespace Paper7.PermissionHardFileCounter
open HCSwitch CopyCuts HCPermissions OrdinaryPermissions PermissionIndexedFile PermissionFilePins
  MatchingPermutation HamiltonianWitness PermanentEncoding TruthComposition QuadraticVerifier.SelectedSamples
open scoped Classical
noncomputable section
variable {N K:ℕ}(root:Fin N)(copy:Fin K)
abbrev L (root:Fin N)(K:ℕ):=(file (PhysicalCells.F root (fun _:Input N K=>true))).length
def port (e:CopyCuts.Edge N):Fin (L root K):=
  ⟨location root (.inr (e,copy)),bounded root (fun _:Input N K=>true) _⟩

def checker :Circuit (CopyCuts.Edge N):=
  MatchingCircuit.hamiltonian (src (loopless N)) (GraphEdgeLists.out (loopless N)) (GraphEdgeLists.incoming (loopless N)) root
def circuit :Circuit (Fin (L root K)):=
  let p:=checker root
  ⟨p.length,renameProgram (port root copy) p.body,p.output⟩

def signs (z:CopyCuts.Edge N→Bool):Input N K→Bool:=OrdinaryPermissions.bits (fun e=>!(z e)) (fun e i=>if i=copy then z e else true)
def io (data:Input N K→Bool)(u:Fin (L root K)):Bool:=((file (PhysicalCells.F root data))[u.val]?).getD false

theorem same (z:CopyCuts.Edge N→Bool):(circuit root copy).eval (io root (signs copy z))=(checker root).eval z:=by
  have feeds:io root (signs copy z) ∘ port root copy=z:=by
    funext e;change ((file (PhysicalCells.F root (signs copy z)))[location root (.inr (e,copy))]?).getD false=_
    rw [read_all];change (if copy=copy then z e else true)=z e;rw [if_pos rfl]
  unfold circuit Circuit.eval
  rw [renameProgram_value,feeds]

theorem test (z:CopyCuts.Edge N→Bool):
    (checker root).eval z=true ↔ ∃c:CycleSet (src (loopless N)) (dst (loopless N)),c.val.val=z:=by
  let G:=loopless N
  refine (MatchingCircuit.hamiltonian_correct (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G) root z).trans ?_
  constructor
  · rintro ⟨hz,cyc⟩;exact ⟨⟨⟨z,hz⟩,cyc⟩,rfl⟩
  · rintro ⟨q,rfl⟩;exact ⟨q.val.property,q.property⟩

theorem original (z:CopyCuts.Edge N→Bool):
    ((circuit root copy).eval (io root (signs copy z))).toNat=
    Fintype.card (model (PhysicalCells.F root (signs copy z))) ∧ (circuit root copy).length≤40*(N+1)^3:=by
  refine ⟨?_,MatchingCircuit.actual_cubic (loopless N) root⟩
  rw [same]
  have h:Fintype.card (model (PhysicalCells.F root (signs copy z)))=
      if ∃c:CycleSet (src (loopless N)) (dst (loopless N)),c.val.val=z then 1 else 0:=
    HCPermissions.only_one (loopless N) root copy z
  rw [h]
  by_cases yes:(checker root).eval z=true
  · rw [yes,if_pos ((test root z).mp yes)];rfl
  · rw [Bool.eq_false_iff.mpr yes,if_neg (fun h=>yes ((test root z).mpr h))];rfl

#print axioms same
#print axioms original
end
end Paper7.PermissionHardFileCounter
