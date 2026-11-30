import Paper7.OrdinaryMenuPermissionCube
import Paper7.OrdinaryMenuDiagonalPhysicalBits

/-! The two actual layouts use the same original chronological formula on
each bare permission input. The hiding layout gives zero on every requested
digit-zero return. The reflected layout recovers every digit of its stated
window from a single designated word at its actual printed precision. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open DefinitionalCNF OrdinaryPermissions NativeNetwork NativeShadow NativeFinite NativeOrder TruncatedProbeMenu
open OrdinaryMenuPublic GlobalParityCompleteHost GlobalParitySignedModels
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] form GlobalParitySignedHost.raw

def surface (j:Job) := OrderedSurface.Input.surface (Chronological.shape j.d) (Chronological.lifted j.clock j.s)

theorem actual_bytes (j:Job) : PermissionIndexedFile.write (surface j) =
    PermissionIndexedFile.write (formula j).F := by
  rcases j with ⟨d,K,clock,x,size_,s,live⟩
  subst K
  exact OrderedSurface.Input.bytes (Chronological.shape d) s

theorem actual_count (j:Job) : Nat.card (model (surface j)) = Nat.card (model (formula j).F) := by
  rcases j with ⟨d,K,clock,x,size_,s,live⟩
  subst K
  exact OrderedSurface.Input.models (Chronological.shape d) s

def pairGeometry (d k:ℕ) (active:Chronological.dimension d=k+2):=Chronological.layout d k active

theorem same_incidence (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2):
    incidences (pairGeometry j.d k active).shape=incidences (surface j) :=
  OrderedSurface.Input.same (Chronological.shape j.d) (Chronological.lifted j.clock j.s)

abbrev dark (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2):=
  (pairGeometry j.d k active).hiddenPrinted (surface j) (same_incidence j k active)
abbrev reflected (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2):=
  let H:=pairGeometry j.d k active
  H.postedWord (surface j) (same_incidence j k active) (Fintype.card (Fin (Chronological.shape j.d).n)+H.units)

theorem original_bit (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2):
    (reflected j k active).val.testBit 0=Chronological.posted j.d k j.K active j.clock j.s := rfl

theorem hidden_groups (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2)
    (q:ℕ) (t:(dark j k active).Point) (p:(dark j k active).Probe)
    (β:(dark j k active).Choice q t) (g:Fin 64) (i:Fin (pairGeometry j.d k active).spec.f.natDegree × Fin 1):
    let H:=pairGeometry j.d k active
    let D:=dark j k active
    (coord H.physicalBasis _ (NativeWords.reduce (Coeff H.spec.f 1) (D.index q t+1)
      (NativePublicTerminal.lift H.physicalOrder D H.physicalBasis q t p β g)) i).val.testBit 0=false :=
  (pairGeometry j.d k active).hiddenGroupDigits (surface j) (same_incidence j k active) q t p β g i

theorem hidden_probes (j:Job) (k:ℕ) (active:Chronological.dimension j.d=k+2)
    (q:ℕ) (t:(dark j k active).Point) (p:(dark j k active).Probe)
    (i:Fin (pairGeometry j.d k active).spec.f.natDegree × Fin 1):
    let H:=pairGeometry j.d k active
    (coord H.physicalBasis _ (ProbeAccess.word H.physicalOrder (dark j k active) q t p) i).val.testBit 0=false :=
  (pairGeometry j.d k active).hiddenProbeDigits (surface j) (same_incidence j k active) q t p i

theorem reflected_digits : ∃F:Input→ℕ,SharpP F ∧
    ∀(j:Job)(k:ℕ)(active:Chronological.dimension j.d=k+2)(i:Fin (k+2+1)),
     (reflected j k active).val.testBit i.val=(F j.x).testBit i.val := by
  obtain ⟨F,member,law⟩:=count
  refine ⟨F,member,?_⟩
  intro j k active i
  have native:= (pairGeometry j.d k active).postedDigits (surface j) (same_incidence j k active)
    (Fintype.card (Fin (Chronological.shape j.d).n)+(pairGeometry j.d k active).units) i
  exact native.trans (congrArg (fun n:ℕ=>n.testBit i.val) ((actual_count j).trans (law j).symm))

#print axioms actual_bytes
#print axioms original_bit
#print axioms hidden_groups
#print axioms hidden_probes
#print axioms reflected_digits
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
