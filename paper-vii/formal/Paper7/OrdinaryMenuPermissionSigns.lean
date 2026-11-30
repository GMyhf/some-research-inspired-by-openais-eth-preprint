import Paper7.OrdinaryMenuPermissionDimensions
import Paper7.GlobalParityPermissionOffsets
import Paper7.NativeValueCountAddresses
import Paper7.NativePublicNumberArithmetic

/-! Serialize all independent negative and positive permission signs in
their actual dense row-major slots. Diagonal placeholders are fixed to
zero and never denote a loopless source arc. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PermissionPresentation
open PermissionDimensions PermanentEncoding HCSwitch OrdinaryPermissions
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
abbrev Pins (d k : ℕ) := Pin (Edge (loopless d)) k
def column {d k : ℕ} : Pins d k → Fin (k+1)
  | .inl _ => 0
  | .inr (_,j) => j.succ
def address {d k : ℕ} (p : Pins d k) : Fin (count d k) :=
  finProdFinEquiv (finProdFinEquiv (arc p).val, column p)
def dense {d k : ℕ} (s : Pins d k → Bool) (i : Fin (count d k)) : Bool :=
  let u : Fin (d*d) × Fin (k+1) := finProdFinEquiv.symm i
  let e : Fin d × Fin d := finProdFinEquiv.symm u.1
  if h : loopless d e.1 e.2 = true then
    let arc_ : Edge (loopless d) := ⟨e,h⟩
    Fin.cases (s (.inl arc_)) (fun j=>s (.inr (arc_,j))) u.2
  else false

theorem address_ {d k : ℕ} (p : Pins d k) :
    (address p).val = GlobalParityPermissionOffsets.offset p := by
  rcases p with e|⟨e,j⟩
  · change 0+(k+1)*(e.val.2.val+d*e.val.1.val)=(e.val.1.val*d+e.val.2.val)*(k+1)+0
    ring
  · change j.val+1+(k+1)*(e.val.2.val+d*e.val.1.val)=(e.val.1.val*d+e.val.2.val)*(k+1)+(j.val+1)
    ring

theorem actual {d k : ℕ} (s : Pins d k → Bool) (p : Pins d k) :
    dense s (address p) = s p := by
  rcases p with e|⟨e,j⟩
  · simp only [dense,address,Equiv.symm_apply_apply,arc,Sum.elim_inl,id_eq,column,
      dif_pos e.property,Fin.cases_zero]
  · simp only [dense,address,Equiv.symm_apply_apply,arc,Sum.elim_inr,column,
      dif_pos e.property,Fin.cases_succ]

structure Job where
  d : ℕ
  k : ℕ
  signs : Pins (d+1) k → Bool

namespace Job
def data (p : Job) : Files.Word := List.ofFn (dense p.signs)
def source (p : Job) : Files.Word := pair (tally (p.d+1)) p.data
def medium (p : Job) : Files.Word :=
  p.data ++ tally (size (p.d+1) p.k - p.data.length)
theorem extent (p : Job) : p.data.length = count (p.d+1) p.k := List.length_ofFn
theorem medium_length (p : Job) : p.medium.length = size (p.d+1) p.k := by
  rw [medium,List.length_append,tally,List.length_replicate,p.extent]
  have h:=count_bound (p.d+1) p.k;omega
theorem actual_cell (p : Job) (i : Pins (p.d+1) p.k) :
    GlobalParityBareSigns.ram (Fields.word p.medium) (GlobalParityPermissionOffsets.offset i) =
      p.signs i := by
  apply GlobalParityBareSigns.word_cell
  rw [← address_ i,medium,List.getElem?_append_left (by rw [p.extent];exact (address i).isLt)]
  rw [List.getElem?_eq_getElem (by rw [p.extent];exact (address i).isLt)]
  exact congrArg some ((List.getElem_ofFn ..).trans (actual p.signs i))

theorem copied : Prints source medium := by
  have n : Prints source (fun p => tally (p.d+1)) := (copy source).first
  have s : Prints source (fun p=>tally p.data.length) := (copy source).second.length_
  have plus1 := s.successor
  have square := NativePublicNumbers.mul source _ _ plus1 plus1
  have room := NativePublicNumbers.add source _ _ square n
  have gap := NativePublicNumbers.sub source _ _ room s
  apply ((copy source).second.append gap).congr
  intro p
  change p.data ++ tally ((p.data.length+1)*(p.data.length+1)+(p.d+1)-p.data.length) = p.medium
  rw [medium,size,←p.extent,pow_two]

end Job
end Paper7.OrdinaryMenuPublic.PermissionPresentation
#print axioms Paper7.OrdinaryMenuPublic.PermissionPresentation.actual
#print axioms Paper7.OrdinaryMenuPublic.PermissionPresentation.Job.copied
