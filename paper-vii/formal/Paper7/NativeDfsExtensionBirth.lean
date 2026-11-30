import Paper7.NativeDfsExtensionGeometry
import Paper7.NativeDfsFrozenFile
import Paper7.NativeDfsRootCoordinates
import Paper7.NativeDfsFileArguments

/-! In the original ell=1 root, every field coordinate has its own
birth bit. Their simultaneous unsigned creation-time lifts give the
actual operand at each requested precision. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.FrozenInput
open NativeBinary NativeFinite MainReconstruction Polynomial PermissionCoordinateInput
open PermissionJetRingRegisters PermissionCompanionPolynomial
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

abbrev Element (p : Profile) (w : ℕ) := AlgebraWord p.f w 1

def packWord (p : Profile) (birth : ℕ) (v : Fin p.e→FinitePrecision.Word birth) : Element p birth :=
  takeJet 1 (JetEntrances.representative (fun _ : Fin 1=>pack (basis p.f p.monic p.deg) birth v))

def data (p : Profile) {w : ℕ} (x : Element p w) := xBlock w 1 p.e (array p.f p.monic p.deg x)
def coords (p : Profile) {w : ℕ} (x : Element p w) (j : Fin p.e) := array p.f p.monic p.deg x 0 j.val

theorem pack_coordinates (p : Profile) (birth : ℕ) (v : Fin p.e→FinitePrecision.Word birth) (j : Fin p.e) :
    coords p (packWord p birth v) j=v j := by
  change array p.f p.monic p.deg _ (0:Fin 1).val j.val=_
  rw [component,packWord,read_take,JetEntrances.represented,coord_pack]

theorem encoded (p : Profile) {w : ℕ} (x : Element p w) :
    data p x=words w p.e (fun j=>array p.f p.monic p.deg x 0 j) := by
  rw [data,RootWord.flatten _ _ _ _ (Nat.zero_lt_succ _)]
  change (List.range 1).flatMap _=_
  rw [show List.range 1=[0] from rfl,List.flatMap_singleton]

theorem bit_length (p : Profile) {w : ℕ} (x : Element p w) : (data p x).length=p.e*w := by
  rw [encoded,PermissionCoordinateInput.bytes]

def raised (p : Profile) (w : ℕ) {b : ℕ} (v : Fin p.e→FinitePrecision.Word b) : Element p w :=
  canonical p.f p.monic p.deg w (packWord p b v)

theorem raised_coordinates (p : Profile) (w : ℕ) {b : ℕ} (v : Fin p.e→FinitePrecision.Word b) (j : Fin p.e) :
    coords p (raised p w v) j=((v j).val:FinitePrecision.Word w) := by
  change array p.f p.monic p.deg _ (0:Fin 1).val j.val=_
  rw [raised,coordinate]
  exact congrArg (fun z : FinitePrecision.Word b=>(z.val : FinitePrecision.Word w)) (pack_coordinates p b v j)

structure Birth where
  field : Profile
  born : ℕ
  work : ℕ
  grows : born≤work
  coeff : Fin field.e→FinitePrecision.Word born
def Birth.operand (q : Birth) := packWord q.field q.born q.coeff
def Birth.source (q : Birth) := Fields.bits (RawFamily.binarySource (by decide:4≤252)
  (params q.born q.work 1 q.field.e) (data q.field q.operand))

theorem birth_file : Prints Birth.source (fun q=>data q.field (raised q.field q.work q.coeff)) := by
  obtain ⟨D,o,F,A,d,clk,works⟩ := FrozenInput.ordinary
  apply (copy Birth.source).raw clk
  intro q
  exact works q.field.f q.field.monic q.field.n q.field.deg q.born q.work 1 q.operand q.grows

end Paper7.NativeDfsExtension
