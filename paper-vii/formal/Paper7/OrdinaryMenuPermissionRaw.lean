import Paper7.OrdinaryMenuPermissionSearch
import Paper7.GlobalParitySignedBinary
import Paper7.OrdinaryMenuDiagonalCubeFiles
import Paper7.NativeValueCNFHeader

/-! One clocked ordinary transducer prints the genuine chronological CNF
straight from an unheaded file at every real public order. It takes the
negative and positive copies from their original individual cells. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation DNNF.Explicit.PinnedFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf CircuitEncoding.Code
open OrdinaryMenuPermissionShape OrdinaryMenuPermissionSearch
open GlobalParityBareSigns GlobalParityCompleteHost GlobalParitySignedModels HCPermissions
open scoped Classical
attribute [local irreducible] Prints Computes form GlobalParitySignedHost.raw

private def n4 : Term 4 := (index (k:=1)).up.up
private def c4 : Term 4 := (index (k:=2)).up
private def l4 : Term 4 := lengthTerm.up.up.up

def plan : ReadPlan 4 := GlobalParityDimensionPlan.measure n4
  (script n4.up index c4.up (l4.up.plus (.constant 1)) l4.up)

def raw : Source 1 := combine (only (Static.constant lengthTerm true)) (scan lengthTerm plan).asSource

private theorem record (d : ℕ) (x : Input) (size_ : x.1 = length_ (d+1))
    (s : Chronological.signs d (PhysicalCells.printedK (d+1)))
    (live : ∀ i,ram x (GlobalParityPermissionOffsets.offset i) = s i) :
    Raw.original raw x = PermissionIndexedFile.write (form d (w d) (PhysicalCells.printedK (d+1)) s) := by
  let n := d+1
  let v : Fin 1 → ℕ := fun _=>x.1
  let u := OrdinaryMenuPermissionSearch.env v n (PhysicalCells.printedK n)
  have nv : n4.eval u = d+1 := by simp only [n4,u,OrdinaryMenuPermissionSearch.env,Term.lifted,index_value,n]
  have cv : c4.eval u = PhysicalCells.printedK (d+1) := by simp only [c4,u,OrdinaryMenuPermissionSearch.env,Term.lifted,index_value,n]
  have lv : l4.eval u = x.1 := by simp only [l4,u,OrdinaryMenuPermissionSearch.env,Term.lifted];rfl
  have positive : 0 < n4.eval u := nv ▸ Nat.succ_pos d
  have len : lengthTerm.eval v = length_ (d+1) := size_
  rw [raw,with_seed,scanned lengthTerm plan v (ram x) (Nat.succ_pos d) len]
  change plan.bits u (ram x) = _
  rw [plan,GlobalParityDimensionPlan.measured _ _ u _ positive,nv]
  let t := extend u (w d)
  apply GlobalParitySignedBinary.inner n4.up index c4.up (l4.up.plus (.constant 1)) l4.up t (ram x) d (w d) _ s
    ((Term.lifted ..).trans nv) (index_value ..) ((Term.lifted ..).trans cv) live
  · change ram x (l4.up.eval t+1:ℕ)=false
    rw [Term.lifted,lv]
    exact (cells x).2.1
  · rw [Term.lifted,lv]
    exact (cells x).1

structure Job where
  d : ℕ
  K : ℕ
  clock : K = PhysicalCells.printedK (d+1)
  x : Input
  size_ : x.1 = (d+1)^2 * (K+1)
  s : Chronological.signs d K
  live : ∀ i,ram x (GlobalParityPermissionOffsets.offset i) = s i

def source (j : Job) := Fields.bits j.x
def formula (j : Job) : CNFPad.Job := CubeFiles.formula j.d j.K j.s

theorem written : Prints source (CNFPad.raw∘formula) := by
  obtain ⟨C,e,time⟩ := Raw.files raw
  unfold Prints
  refine ⟨Raw.machine raw,Raw.port raw,_,C,e,time,?_⟩
  intro j
  rcases j with ⟨d,K,clock,x,size_,s,live⟩
  subst K
  change Fields.word (Raw.original raw (Fields.word (Fields.bits x))) = _
  rw [Fields.word_bits]
  exact congrArg Fields.word (record d x size_ s live)

theorem declared : Prints source (OrdinaryMenuPublic.LiteralFiles.source∘formula) := by
  let bytes := CNFPad.raw∘formula
  have decoded (j:Job) : BinaryIndex.value (field (formula j).b (formula j).n)=(formula j).n :=
    BinaryIndex.field_val _ _ (by have val_:=CNFPad.old_range (formula j);omega)
  have n : Prints bytes (fun j=>tally (formula j).n) := by
    apply (CNFPad.bounded_number bytes _ (fun j=>(bytes j).length) (CNFPad.variables_binary.reindex formula)
      (copy bytes).length_ (fun j=>(decoded j).le.trans (GlobalParityHostBounds.formed j.d j.K j.s).2.2.2)).congr
    exact fun j=>congrArg tally (decoded j)
  exact (written.then_ n).both written

theorem count : ∃F:Input→ℕ,SharpP F ∧
    ∀ j:Job,F j.x=Nat.card (OrdinaryPermissions.model (formula j).F) := by
  obtain ⟨F,mem,eq_⟩ := CNFLanguage.fromSource source formula declared
  exact ⟨F,mem,fun j=>by simpa only [source,Fields.word_bits] using eq_ j⟩

theorem all_bits : ∃F:Input→ℕ,SharpP F ∧
    ∀(j:Job)(k:ℕ)(active:Chronological.dimension j.d=k+2),
      (F j.x).testBit 0 = Chronological.posted j.d k j.K active j.clock j.s := by
  obtain ⟨F,member,eq_⟩ := count
  exact ⟨F,member,fun j k active=>(congrArg (fun n:ℕ=>n.testBit 0) (eq_ j)).trans
    (CubeFiles.posted j.d j.K k j.clock j.s active)⟩

#print axioms written
#print axioms count
#print axioms all_bits
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
