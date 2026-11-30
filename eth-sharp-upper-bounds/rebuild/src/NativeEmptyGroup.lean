import NativeTestBook

/-! An empty balanced test block is retained as a vertex. Its dummy test
row has no enabled incidence and no monomials: the actual tracked Jet
contribution is the exact ring identity, not just residue-equivalent. -/
noncomputable section
namespace SharpETH.Compact.NativeEmptyGroup
open Paper7 Polynomial NativeDfsControl.Files NativeDfsControl.Archive NativePhysicalSlots.Stream
open scoped BigOperators Polynomial

theorem track_zero (d : Nat) : MainParity.track d 0=1 := by
  have pol : MainParity.track d 0 =
      C ((MainParity.digit (MainParity.printed d) 0).eval 0) := by
    ext j
    cases j with
    | zero => simp [MainParity.track_coeff]
    | succ j =>
      rw [MainParity.track_coeff,coeff_C]
      simp [MainParity.h]
  have e := MainParity.track_eval d 0
  rw [pol,eval_C] at e
  have one : (MainParity.printed d).eval 0=1 := by
    rw [MainParity.printed_formula]
    simp only [sub_zero,one_pow,one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ h; simp [zero_pow h]
    · simp
  rw [pol,e,one,map_one]

theorem jet_zero (p d : Nat) : trackJet p d 0=1 := by
  rw [trackJet,track_zero,Polynomial.map_one,map_one]

def item (w : Nat) : NativeTestProjection.Item w :=
  ⟨fun _=>false,[]⟩

theorem empty_slots (w : Nat) : NativePhysicalSlots.slots (item w).flags=[] := by
  unfold NativePhysicalSlots.slots
  simp [item]

theorem no_selection (w : Nat) (data : Fin w → Bool) :
    (NativeTestProjection.Query.mk w data (item w)).job.selected=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j _
  have h := j.isLt
  change j.val < (NativePhysicalSlots.slots (item w).flags).length at h
  rw [empty_slots] at h
  simp at h

def source (w : Nat) := pair (List.replicate w false) ([] : List Bool)

theorem literal_row (w : Nat) (data : Fin w → Bool) :
    pair (List.ofFn (item w).flags)
      (NativeTestProjection.Query.mk w data (item w)).bank = source w := by
  simp [source,item,NativeTestProjection.Query.bank,MonomialScan.query,
    Query.bank,NativeMoment.blocks,List.ofFn_eq_map]

theorem prints_dummy_row : Prints tally source := by
  let z := (copy tally).then_ (substitute tally (fun _=>[false]))
  apply (z.both (constant tally [])).congr
  intro w
  unfold source
  rw [←List.map_eq_flatMap,List.map_const']
  simp [tally]

theorem dummy_jet (w p d : Nat) (data : Fin w → Bool) :
    let x := (NativeTestProjection.Query.mk w data (item w)).job
    MainDifferences.diff x.selected
      (fun T=>trackJet p d (monomialCount x.terms T : Int)) = 1 := by
  dsimp only
  rw [no_selection,MainDifferences.diff]
  simp [NativeTestProjection.Query.job,item,monomialCount,jet_zero]

def exactJob (p d Y w : Nat) (x : Fin w → Bool) : NativeTestBook.Job :=
  ⟨0,w,p,d,Y,x,fun _=>item w,fun _=>Nat.zero_le _⟩

def staticBook (w : Nat) := book [(TrackedLocalCall.key 0 0,source w)]

theorem exact_book (p d Y w : Nat) (x : Fin w → Bool) :
    book (exactJob p d Y w x).frames=staticBook w := by
  have h : (List.finRange 1 : List (Fin 1))=[0] := by decide
  unfold NativeTestBook.Job.frames
  change book ((List.finRange 1).map
    (fun i : Fin 1=>(TrackedLocalCall.key 0 i.val,(exactJob p d Y w x).row i)))=_
  rw [h,List.map_singleton]
  have e : (exactJob p d Y w x).row 0=source w := literal_row w x
  rw [e]
  rfl

theorem prints_static_book : Prints tally staticBook := by
  let k := fun _ : Nat=>(List.ofFn (TrackedLocalCall.key 0 0))
  have key : Prints tally k := constant tally (List.ofFn (TrackedLocalCall.key 0 0))
  apply ((key.both prints_dummy_row).then_ (annotated k source)).congr
  intro w
  simp [k,staticBook,book]

theorem neutral_value (p d Y w : Nat) (x : Fin w → Bool) :
    (exactJob p d Y w x).exactJob.value=1 := by
  unfold IsolatedProduct.Job.value
  change (∏i : Fin 1,(exactJob p d Y w x).exactJob.valueAt i)=1
  rw [Fin.prod_univ_one]
  exact dummy_jet w p d x

#print axioms exact_book
#print axioms prints_static_book
#print axioms neutral_value
#print axioms track_zero
#print axioms jet_zero
#print axioms literal_row
#print axioms prints_dummy_row
#print axioms dummy_jet
end SharpETH.Compact.NativeEmptyGroup