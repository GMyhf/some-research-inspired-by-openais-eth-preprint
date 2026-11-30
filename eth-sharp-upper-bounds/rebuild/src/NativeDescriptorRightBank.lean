import NativeDescriptorRightFiber

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open SharpETH.Compact.ActualTrack (gather gathered)

structure RightNonempty where
  b : NativeBucket.Job
  pos : 0<b.varsBlock.set.card

def RightNonempty.more (a : RightNonempty) := a.b.varsBlock.set.card-1

theorem RightNonempty.more_eq (a : RightNonempty) :
    a.more+1=a.b.varsBlock.set.card := Nat.sub_add_cancel (Nat.succ_le_iff.mpr a.pos)

def RightNonempty.row (a : RightNonempty) (i : Fin (a.more+1)) : VarSite :=
  ⟨a.b, Fin.cast a.more_eq i⟩

def RightNonempty.word (a : RightNonempty) (i : Fin (a.more+1)) :=
  (a.row i).mask++[true]

def RightNonempty.bank (a : RightNonempty) :=
  (List.finRange (a.more+1)).flatMap a.word

def RightNonempty.base (a : RightNonempty) :=
  pair (tally a.b.varsBlock.set.card) (rightGroupRaw a.b)

abbrev RightSite := RightNonempty × Nat
def RightSite.file (a : RightSite) := pair a.1.base (tally a.2)
def RightSite.index (a : RightSite) : Fin (a.1.more+1) :=
  ⟨min a.1.more a.2,Nat.lt_succ_of_le (min_le_left ..)⟩

theorem measured_fiber_at : Computes RightSite.file
    (fun s=>s.1.word s.index) := by
  let p := copy RightSite.file
  let t := fun s : RightSite=>tally s.1.b.varsBlock.set.card
  let ix := fun s : RightSite=>tally s.2
  let from_ := fun s : RightSite=>rightGroupRaw s.1.b
  have n : Prints RightSite.file t := p.first.first
  have j : Prints RightSite.file ix := p.second
  have data : Prints RightSite.file from_ := p.first.second
  have more_ : Prints RightSite.file (fun s=>tally s.1.more) := by
    apply ((n.both (constant RightSite.file [true])).then_
      (difference t (fun _ : RightSite=>[true]))).congr
    intro s
    simp [t,RightNonempty.more,tally]
  have ord := ActualPascal.smaller (n:=fun s : RightSite=>s.1.more) (a:=Prod.snd) more_ j
  let r := fun s : RightSite=>s.1.row s.index
  have pre : Prints RightSite.file (VarSite.file ∘ r) := by
    apply (data.both ord).congr
    intro s
    rfl
  exact pre.computes.then_ (right_fiber_word.reindex r)

theorem measured_fiber_bank : Computes (rightGroupRaw ∘ RightNonempty.b)
    RightNonempty.bank := by
  let src := rightGroupRaw ∘ RightNonempty.b
  let p := copy src
  let count_ := right_count.reindex RightNonempty.b
  have b : Computes src RightNonempty.base := count_.both p.computes
  let q := copy RightNonempty.base
  have more_ : Prints RightNonempty.base (fun s=>tally s.more) := by
    apply ((q.first.both (constant RightNonempty.base [true])).then_
      (difference (fun s : RightNonempty=>tally s.b.varsBlock.set.card) (fun _=>[true]))).congr
    intro s
    simp [RightNonempty.more,tally]
  have run := gather RightNonempty.base RightNonempty.more
    (fun a j=>a.word (RightSite.index (a,j))) measured_fiber_at
  apply (((b.then_ (more_.both q).computes).then_ run)).congr
  intro a
  unfold gathered RightNonempty.bank
  rw [← List.map_coe_finRange]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have e : RightSite.index (a,j.val)=j := by
    apply Fin.ext
    exact min_eq_right (Nat.le_of_lt_succ j.isLt)
  change a.word (RightSite.index (a,j.val))=a.word j
  rw [e]

#print axioms measured_fiber_at
#print axioms measured_fiber_bank
end SharpETH.Compact.NativeDescriptorMonomials


