import Paper7.AlgebraPermissionExposedEnvelopeBudget
import Paper7.AlgebraPermissionExposedResponseFile

/-! The complete genuine replies and every declared input variable
are charged, even for an input with no occurrences. The standard
binary representation of the unpadded return stream has a polynomial
bound in this original explicit-declaration source. -/
namespace Paper7.PermissionExposedDeclaredEnvelope
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedGeometry PermissionExposedNamedIncidence
  PermissionExposedEnvelopeFields PermissionExposedEnvelopeCore PermissionTransferRank PermissionTransferTables
  PermissionExposedResponseSource WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)

theorem size (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    (PermissionExposedResponseSource.source F geo full j p P dt).1=
      (width n F.length+F.length+2*(write F).length+2*n+p+P+dt+(tail F geo full j p P dt).length+2)*8:=by
  simp [PermissionExposedResponseSource.source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,
    PermissionExposedRawPostFile.dim,data,PermissionExposedRawPostCore.preBytes,
    PermissionExposedPostState.blanks,tail]
  ring

def fee (p P dt a:ℕ):=(4*a+p+P+dt+PermissionExposedEnvelopeBudget.fee p P dt a+2)*8
theorem polynomial (p P dt:ℕ):PolyBound (fee p P dt):=by
  let X:PolyBound (fun x:ℕ=>x):=PolyBound.identity
  exact PolyBound.mul (PolyBound.add (PolyBound.add (PolyBound.add (PolyBound.add (PolyBound.add
    (PolyBound.mul (PolyBound.constant 4) X) (PolyBound.constant p)) (PolyBound.constant P)) (PolyBound.constant dt))
    (PermissionExposedEnvelopeBudget.polynomial p P dt)) (PolyBound.constant 2)) (PolyBound.constant 8)

theorem charged (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    (PermissionExposedResponseSource.source F geo full j p P dt).1≤fee p P dt (PermissionExposedAutomaticLayout.source F).1:=by
  let a:=(PermissionExposedAutomaticLayout.source F).1
  have orig: a=(width n F.length+F.length+2*(write F).length+n+1)*8:=PermissionExposedAutomaticLayout.input_length F
  have bound:=PermissionExposedEnvelopeBudget.declared F geo full j p P dt
  rw [PermissionExposedEnvelopeFields.size] at bound
  change _≤PermissionExposedEnvelopeBudget.fee p P dt a at bound
  rw [size];change _≤(4*a+p+P+dt+PermissionExposedEnvelopeBudget.fee p P dt a+2)*8
  apply Nat.mul_le_mul_right
  omega

#print axioms size
#print axioms charged
end Paper7.PermissionExposedDeclaredEnvelope
