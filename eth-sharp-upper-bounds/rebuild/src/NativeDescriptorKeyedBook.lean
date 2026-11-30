import NativeDescriptorGroupTape
import NativeTestBook

noncomputable section

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive ReductionLanguages
open SharpETH.Compact.ActualTrack (limitInput gather gathered)

structure NonemptyGroup where
  b : NativeBucket.Job
  pos : 0<b.rowsBlock.set.card

def NonemptyGroup.more (a : NonemptyGroup) := a.b.rowsBlock.set.card-1

theorem NonemptyGroup.more_eq (a : NonemptyGroup) :
    a.more+1=a.b.rowsBlock.set.card :=
  Nat.sub_add_cancel (Nat.succ_le_iff.mpr a.pos)

def NonemptyGroup.item (a : NonemptyGroup) (i : Fin (a.more+1)) :=
  from_relative ⟨a.b,Fin.cast a.more_eq i⟩

def NonemptyGroup.row (a : NonemptyGroup) (i : Fin (a.more+1)) :=
  let x := a.item i
  pair (List.ofFn x.item.flags)
    (NativeTestProjection.Query.mk x.payload.group.length (fun _=>false) x.item).bank

def NonemptyGroup.frames (a : NonemptyGroup) : List (Frame (a.more+1)) :=
  (List.finRange (a.more+1)).map (fun i=>(TrackedLocalCall.key a.more i.val,a.row i))

def NonemptyGroup.base (a : NonemptyGroup) :=
  pair (tally a.b.rowsBlock.set.card) (groupRaw a.b)

def Site := NonemptyGroup × Nat
def Site.file (s : Site) := pair s.1.base (tally s.2)
def Site.index (s : Site) : Fin (s.1.more+1) :=
  ⟨min s.1.more s.2, Nat.lt_succ_of_le (min_le_left ..)⟩
def Site.word (s : Site) := 
  stamp (List.ofFn (TrackedLocalCall.key s.1.more s.index.val)) (s.1.row s.index)

theorem stamped_group_row : Computes Site.file Site.word := by
  let p := copy Site.file
  have size : Prints Site.file (fun s=>tally (s.1.more+1)) := by
    apply p.first.first.congr
    intro s
    rw [s.1.more_eq]
  have more_ : Prints Site.file (fun s=>tally s.1.more) := by
    apply ((size.both (constant Site.file [true])).then_
      (difference (fun s : Site=>tally (s.1.more+1)) (fun _=>[true]))).congr
    intro s
    simp [tally]
  have idx : Prints Site.file (fun s=>tally s.index.val) := ActualPascal.smaller more_ p.second
  have key := PascalFrame.cut size idx (fun s=>Nat.le_of_lt_succ s.index.isLt)
  let rel := fun s : Site=> (⟨s.1.b,Fin.cast s.1.more_eq s.index⟩ : Relative)
  have prep : Prints Site.file (relativeSource ∘ rel) := p.first.second.both idx
  have row := prep.computes.then_ (relative_payload.reindex rel)
  exact (key.computes.both row).then_
    (annotated (fun s : Site=>List.ofFn (TrackedLocalCall.key s.1.more s.index.val))
      (fun s=>s.1.row s.index)).computes

theorem measured_book : Computes (groupRaw ∘ NonemptyGroup.b)
    (fun a=>book a.frames) := by
  let src := groupRaw ∘ NonemptyGroup.b
  let p := copy src
  let c := group_row_count.reindex NonemptyGroup.b
  have base : Computes src NonemptyGroup.base := c.both p.computes
  let b := copy NonemptyGroup.base
  have more_ : Prints NonemptyGroup.base (fun a=>tally a.more) := by
    apply ((b.first.both (constant NonemptyGroup.base [true])).then_
      (difference (fun a : NonemptyGroup=>tally a.b.rowsBlock.set.card) (fun _=>[true]))).congr
    intro a
    simp [NonemptyGroup.more,tally]
  let do_ := gather NonemptyGroup.base NonemptyGroup.more (fun a j=>Site.word (a,j))
    stamped_group_row
  apply (((base.then_ (more_.both b).computes).then_ do_)).congr
  intro a
  unfold gathered NonemptyGroup.frames book
  rw [← List.map_coe_finRange]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have e : Site.index (a,j.val)=j := by
    apply Fin.ext
    exact min_eq_right (Nat.le_of_lt_succ j.isLt)
  change (stamp (List.ofFn (TrackedLocalCall.key a.more (Site.index (a,j.val)).val))
    (a.row (Site.index (a,j.val)))) =
    stamp (List.ofFn (TrackedLocalCall.key a.more j.val)) (a.row j)
  rw [e]

#print axioms stamped_group_row
#print axioms measured_book
end SharpETH.Compact.NativeDescriptorMonomials



