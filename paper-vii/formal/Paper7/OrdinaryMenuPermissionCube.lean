import Paper7.OrdinaryMenuPermissionRaw
import Paper7.OrdinaryMenuPermissionSigns

/-! Each point of the full permission cube has the original dense
bare word. All diagonal placeholders stay in their declared positions.
Every correctly sized bare input also denotes its own read signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryMenuPublic.PermissionPresentation OrdinaryMenuPublic.PermissionDimensions
open GlobalParityBareSigns NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def full (d : ℕ) (s : Chronological.signs d (PhysicalCells.printedK (d+1))) :
    OrdinaryMenuPublic.PermissionPresentation.Job := ⟨d,_,s⟩

theorem genuine_cell (p : OrdinaryMenuPublic.PermissionPresentation.Job) (i : Pins (p.d+1) p.k) :
    ram (Fields.word p.data) (GlobalParityPermissionOffsets.offset i)=p.signs i := by
  apply word_cell
  rw [←address_ i,List.getElem?_eq_getElem (by rw [p.extent];exact (address i).isLt)]
  exact congrArg some ((List.getElem_ofFn ..).trans (actual p.signs i))

def ofSigns (d : ℕ) (s : Chronological.signs d (PhysicalCells.printedK (d+1))) : Job where
  d := d
  K := PhysicalCells.printedK (d+1)
  clock := rfl
  x := Fields.word (full d s).data
  size_ := by
    change (full d s).data.length = (d+1)^2*(PhysicalCells.printedK (d+1)+1)
    rw [(full d s).extent]
    change (d+1)*(d+1)*(PhysicalCells.printedK (d+1)+1) = _
    rw [pow_two]
  s := s
  live := genuine_cell (full d s)

def ofInput (d : ℕ) (x : Input) (size_ : x.1=OrdinaryMenuPermissionShape.length_ (d+1)) : Job where
  d := d
  K := PhysicalCells.printedK (d+1)
  clock := rfl
  x := x
  size_ := size_
  s := fun i=>ram x (GlobalParityPermissionOffsets.offset i)
  live := fun _=>rfl

theorem every_order : ∃F:Input→ℕ,SharpP F ∧
    (∀(d k:ℕ)(s:Chronological.signs d (PhysicalCells.printedK (d+1)))(active:Chronological.dimension d=k+2),
      (F (Fields.word (full d s).data)).testBit 0 = Chronological.posted d k _ active rfl s) ∧
    ∀(d k:ℕ)(x:Input)(size_:x.1=OrdinaryMenuPermissionShape.length_ (d+1))(active:Chronological.dimension d=k+2),
      (F x).testBit 0=Chronological.posted d k _ active rfl (ofInput d x size_).s := by
  obtain ⟨F,member,h⟩ := all_bits
  exact ⟨F,member,fun d k s active=>h (ofSigns d s) k active,
    fun d k x size_ active=>h (ofInput d x size_) k active⟩

#print axioms every_order
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
