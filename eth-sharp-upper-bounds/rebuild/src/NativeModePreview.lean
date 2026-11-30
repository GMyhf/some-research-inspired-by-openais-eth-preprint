import NativeModeLocalSemantics
import NativeDescriptorSelector
import NativeBucketEndpoint
import NativeRawMenu
import NativeBucketEnvelope
import NativePortFilter
import NativeIncidenceRowCount
import NativeBlockGroupWidth
import TrackGather
import NativeDescriptorGroupOrder
import NativeDescriptorRightTape
import NativeDescriptorKeyedBook
import NativeDescriptorRightMeaning
import NativeGroupedTests
import NativeGroupedVariable
import NativeEmptyGroup
import NativeVertexCall




/-! A mode supplies only its ordered degree requests. Compaction widths,
original counts and the canonical bucket endpoint identities are measured. -/
set_option autoImplicit false





set_option autoImplicit false





set_option autoImplicit false









set_option autoImplicit false
namespace SharpETH.Compact.NativeModeFrameSeek
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeSupportNormalize (pair_cat)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Job where
  header : List Bool
  rows : List (List Bool)
  i : Fin rows.length

def Job.file (a : Job) := pair (tally a.i.val) (pair a.header (serial a.rows))
def Job.out (a : Job) := a.rows.get a.i

def byteRow (rows : List (List Bool)) :=
  pair (rows.headD []) (serial rows.tail)

theorem byteRow_exact (rows : List (List Bool)) :
    byteRow rows=if rows=[] then pair [] [] else serial rows := by
  cases rows <;> simp [byteRow,serial,pair_cat]

private theorem plen (x y : List Bool) : (pair x y).length=2*x.length+1+y.length :=
  pair_length x y

theorem frame_drop_le (rows : List (List Bool)) (j : Nat) :
    (serial (rows.drop j)).length≤(serial rows).length := by
  induction rows generalizing j with
  | nil => simp
  | cons a rs ih =>
    cases j with
    | zero => simp
    | succ j =>
      change (serial (rs.drop j)).length≤(serial (a::rs)).length
      have s := ih j
      have e := byteRow_exact (a::rs)
      simp only [List.cons_ne_nil,if_false,byteRow,List.headD_cons,List.tail_cons] at e
      rw [← e,plen]
      omega

def Job.state (a : Job) (j : Nat) :=
  pair a.header (pair (tally (a.i.val-j)) (serial (a.rows.drop (min j a.i.val))))

theorem tick : Computes
    (fun x : Σ a : Job, Fin (a.i.val+1)=>false::x.1.state x.2.val)
    (fun x=>decide (x.2.val+1=x.1.i.val+1)::x.1.state (x.2.val+1)) := by
  let src := fun x : Σ a : Job,Fin (a.i.val+1)=>false::x.1.state x.2.val
  let v := fun x : Σ a : Job,Fin (a.i.val+1)=>tally (x.1.i.val-x.2.val)
  let rs := fun x : Σ a : Job,Fin (a.i.val+1)=>x.1.rows.drop (min x.2.val x.1.i.val)
  let r : Prints src (fun x=>x.1.state x.2.val) := dropOne (fun _=>false) _
  have rem : Prints src v := r.second.first
  have tail_ : Prints src (fun x=>serial (rs x).tail) := by
    have frames : Prints src (fun x=>byteRow (rs x)) := by
      apply r.second.second.congr
      intro x
      have h : (rs x)≠[] := by
        intro h
        have e : (rs x).length=0 := by rw [h];rfl
        rw [show (rs x).length=x.1.rows.length-min x.2.val x.1.i.val from List.length_drop] at e
        have b := x.1.i.isLt
        omega
      rw [byteRow_exact,if_neg h]
    exact frames.second
  have prev : Prints src (fun x=>tally ((x.1.i.val-x.2.val)-1)) := by
    apply ((rem.both (constant src [true])).then_ (difference v (fun _=>[true]))).congr
    intro x
    simp [v,tally]
  let live := (r.first.both (prev.both tail_))
  have halt : Prints src (fun x=>[decide (x.2.val+1=x.1.i.val+1)]) := by
    apply (rem.ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    have h0:=x.2.isLt
    by_cases h:x.2.val=x.1.i.val
    · simp [v,h,tally]
    · have h' : 0<x.1.i.val-x.2.val := by omega
      simp [v,h,tally,Nat.ne_of_gt h']
  have selected := SharpUpper.Canonical.Loop.Computes.selectEmpty rem.computes r.computes live.computes
  apply (halt.computes.append selected).congr
  intro x
  have le : x.2.val≤x.1.i.val := Nat.le_of_lt_succ x.2.isLt
  by_cases eq : x.2.val=x.1.i.val
  · have star : x.1.state x.2.val=x.1.state (x.2.val+1) := by
      simp [Job.state,eq]
    simp [v,eq,tally]
    simpa only [eq] using star
  · have pos : x.1.i.val-x.2.val≠0 := by omega
    have a : min x.2.val x.1.i.val=x.2.val := min_eq_left le
    have b : min (x.2.val+1) x.1.i.val=x.2.val+1 := min_eq_left (by omega)
    have c : x.1.i.val-x.2.val-1=x.1.i.val-(x.2.val+1) := by omega
    simp [v,pos,tally,Job.state,rs,a,b,c,List.tail_drop]

theorem head_after_drop {α : Type} (xs : List α) (i : Fin xs.length) (d : α) :
    (xs.drop i.val).headD d=xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero => rfl
    | succ i =>
      have h : i<xs.length := by simpa using hi
      exact ih ⟨i,h⟩

theorem measured_row_at : Computes Job.file Job.out := by
  let N := fun a : Job=>a.i.val+1
  have loop := computes_trajectory N Job.state (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=1) (by
    intro a
    simp only [N,Job.state,plen,List.drop_zero,Nat.zero_min,Nat.sub_zero,tally,
      List.length_replicate,pow_one]
    omega) (by
    intro a j _
    have h := frame_drop_le a.rows (min j a.i.val)
    have z : a.i.val-j≤a.i.val := Nat.sub_le ..
    simp only [Job.state,plen,List.drop_zero,Nat.zero_min,Nat.sub_zero,tally,
      List.length_replicate,pow_one]
    omega) tick
  let p := copy Job.file
  have entry : Prints Job.file (fun a=>a.state 0) := by
    apply (p.second.first.both (p.first.both p.second.second)).congr
    intro a
    simp [Job.state]
  let s := fun a : Job=>a.state (N a)
  let o := copy s
  let tailRows := fun a : Job=>a.rows.drop a.i.val
  have nonempty (a : Job) : tailRows a≠[] := by
    unfold tailRows
    exact fun h=>Nat.not_le_of_gt a.i.isLt ((List.drop_eq_nil_iff).mp h)
  have frames : Prints s (fun a=>byteRow (tailRows a)) := by
    apply o.second.second.congr
    intro a
    rw [byteRow_exact,if_neg (nonempty a)]
    change serial (a.rows.drop (min (a.i.val+1) a.i.val))=_
    rw [min_eq_right (Nat.le_succ _)]
  have final_ : Prints s Job.out := by
    apply frames.first.congr
    intro a
    change (tailRows a).headD [] = a.rows.get a.i
    rw [head_after_drop a.rows a.i []]
  exact (entry.computes.then_ loop).then_ final_.computes

#print axioms measured_row_at
#print axioms frame_drop_le
#print axioms tick

end SharpETH.Compact.NativeModeFrameSeek




set_option autoImplicit false
noncomputable section





set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Base Request Slot sAt Wires selection)
open NativeBlockGroup (Group)
open RawMenu (Job)

structure RowSite (side : Bool) where
  menu : RawMenu.Job (widthPlan side)
  req : Request

def RowSite.src {side : Bool} (s : RowSite side) :=
  pair s.menu.src s.req.file

def RowSite.selectInput {side : Bool} (s : RowSite side) : Site side :=
  (opposite side s.req,s.menu)

def RowSite.selector {side : Bool} (s : RowSite side) :=
  s.selectInput.toSelector.requests.flatMap (NativeDescriptorMonomials.segment (opposite side s.req))

def RowSite.output {side : Bool} (s : RowSite side) :=
  let N := (selection s.menu.a s.req).b.Ngh
  pair (tally N) (pair (tally s.req.d) (pair s.selector (tally N)))

theorem actual_descriptor_row (side : Bool) :
    Computes (RowSite.src (side:=side)) RowSite.output := by
  let src := RowSite.src (side:=side)
  let r := copy src
  let k := fun s : RowSite side=>selection s.menu.a s.req
  have original : Prints src (Selection.src ∘ k) := by
    let top := r.first.first
    let req := r.second
    exact req.second.second.both
      ((top.first.both (req.first.both req.second.first)).both top.second)
  let env := copy (fun s : RowSite side=>(k s).out)
  have count_ := original.computes.then_ ((actual_envelope.reindex k).then_ env.second.second.second.first.computes)
  have opposite_ : Prints src (fun s=>tally (opposite side s.req)) := by
    cases side
    · exact r.second.second.first
    · exact r.second.first
  have selector_ : Computes src (fun s : RowSite side=>s.selector) :=
    (opposite_.both r.first).computes.then_
      ((exact_measured_selector side).reindex RowSite.selectInput)
  exact count_.both (r.second.second.second.computes.both (selector_.both count_))

def Mode.rowSite (m : Mode) (side : Bool) (g : Fin m.a.J)
    (i : Fin (m.more side g+1)) : RowSite side :=
  let q := m.slot side g i
  ⟨groupMode m.a m.d side g,⟨q.1.val,q.2.val,m.d q⟩⟩

theorem physical_native_row (m : Mode) (side : Bool) (g : Fin m.a.J)
    (x : Wires m.a m.d→Bool) (i : Fin (m.more side g+1)) :
    (m.rowSite side g i).output = (m.group side g x).row i := by
  unfold RowSite.output Group.row
  rw [m.group_selector]
  cases side <;> rfl

/-- Compute the original count, degree, actual-port selector and original
mask width required at this real D1 local group's block row. -/
theorem actual_native_group_row (side : Bool) :
    Computes
      (fun z : Σ m : Mode,Σ g : Fin m.a.J,Fin (m.more side g+1)=>(z.1.rowSite side z.2.1 z.2.2).src)
      (fun z=>(z.1.group side z.2.1 (fun _=>false)).row z.2.2) := by
  apply ((actual_descriptor_row side).reindex
    (fun z : Σ m : Mode,Σ g : Fin m.a.J,Fin (m.more side g+1)=>z.1.rowSite side z.2.1 z.2.2)).congr
  intro z
  exact physical_native_row z.1 side z.2.1 (fun _=>false) z.2.2

#print axioms actual_descriptor_row
#print axioms physical_native_row
#print axioms actual_native_group_row
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Base Request)
open RawMenu (Plan Job collect frame)
open Endpoint (point)
open NativeDfsLeaf.MaskFile (choose)
open SharpUpper.Canonical (serial)

abbrev FilterBase := Base × Nat
def FilterBase.file (a : FilterBase) := pair (tally a.2) a.1.file

def sameGroup (side : Bool) (a : FilterBase) (r : Request) : Bool :=
  decide ((if side then r.h else r.g)=a.2)

def filterPlan (side : Bool) : Plan FilterBase where
  Elem _ := Request
  base := FilterBase.file
  field _ := Request.file
  out a r := if sameGroup side a r then pair r.file [] else []
  default _ := ⟨0,0,0⟩

theorem filter_step (side : Bool) :
    Computes (filterPlan side).raw
      (fun u : Σ a : FilterBase,(filterPlan side).Elem a=>(filterPlan side).out u.1 u.2) := by
  let src := (filterPlan side).raw
  let p := copy src
  let check := fun u : Σ a : FilterBase,(filterPlan side).Elem a=>
    (⟨u.1.2,(u.2.g,u.2.h)⟩ : Σ a,(NativeDescriptorMonomials.selectorPlan side).Elem a)
  have fr : Prints src ((NativeDescriptorMonomials.selectorPlan side).raw ∘ check) :=
    p.first.first.both (p.second.first.both p.second.second.first)
  have check_ : Computes src (fun u=>[sameGroup side u.1 u.2]) :=
    fr.computes.then_ ((NativeDescriptorMonomials.row_flag side).reindex check)
  let y := fun u : Σ a : FilterBase,(filterPlan side).Elem a=>pair u.2.file []
  have yes : Prints src y := p.second.both (constant src [])
  let z := fun u : Σ a : FilterBase,(filterPlan side).Elem a=>
    pair [sameGroup side u.1 u.2] (pair (y u) [])
  let q := copy z
  have pack : Computes src z := check_.both (yes.both (constant src [])).computes
  have flag : Prints z (fun u=>[sameGroup side u.1 u.2]) := q.first
  exact pack.then_ (choose flag q.second.first q.second.second).computes

theorem kept_frames (side : Bool) (a : FilterBase) (rs : List Request) :
    rs.flatMap ((filterPlan side).out a)=RawMenu.frame ((rs.filter (sameGroup side a)).map Request.file) := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    cases h:sameGroup side a x with
    | false => simp [filterPlan,h]
    | true =>
      simp [filterPlan,h,RawMenu.frame,serial]
      rfl

def wholeMode (m : Mode) : List Request :=
  (Menu.indices m.a).map (fun q=>⟨q.1.val,q.2.val,m.d q⟩)

def modeGroupPrep (side : Bool) (u : Σ m : Mode, Fin m.a.J) :
    RawMenu.Job (filterPlan side) :=
  ⟨(u.1.a,u.2.val),wholeMode u.1⟩

theorem kept_exact (side : Bool) (u : Σ m : Mode,Fin m.a.J) :
    ((modeGroupPrep side u).requests.filter (sameGroup side (modeGroupPrep side u).a)) =
      (groupMode u.1.a u.1.d side u.2).requests := by
  unfold modeGroupPrep wholeMode groupMode groupIndices
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro q _
  cases side <;> simp [sameGroup,endpoint,Fin.ext_iff]

/-- No substream is supplied: this physically selects the vertex's
ordered degree records from the whole compact mode schedule. -/
theorem actual_group_requests (side : Bool) :
    Computes (fun u=>(modeGroupPrep side u).src)
      (fun u=>(groupMode u.1.a u.1.d side u.2).src) := by
  have filter_ := (collect (filterPlan side)
    (constant FilterBase.file (Request.file ⟨0,0,0⟩)) (filter_step side)).reindex
    (modeGroupPrep side)
  let p := copy (fun u=>(modeGroupPrep side u).src)
  apply (p.first.second.computes.both filter_).congr
  intro u
  unfold RawMenu.Job.out RawMenu.Job.src
  simp only [Function.comp_apply]
  rw [kept_frames,kept_exact]
  rfl

#print axioms filter_step
#print axioms kept_exact
#print axioms actual_group_requests
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata





set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open Menu (Base Request)
open NativeBlockGroup (Group)
open SharpETH.Compact.ActualTrack (gather gathered)
open SharpUpper.Canonical (serial)

abbrev GroupInput := Σ m : Mode, Fin m.a.J
def groupInput (side : Bool) (s : GroupInput) :=
  (groupMode s.1.a s.1.d side s.2).src
def moreInput (side : Bool) (s : GroupInput) := s.1.more side s.2
abbrev BankSite := GroupInput × Nat
def BankSite.src (side : Bool) (s : BankSite) := pair (groupInput side s.1) (tally s.2)
def BankSite.idx (side : Bool) (s : BankSite) : Fin (moreInput side s.1+1) :=
  ⟨min (moreInput side s.1) s.2,Nat.lt_succ_of_le (min_le_left ..)⟩
def BankSite.rowSite (side : Bool) (s : BankSite) :=
  s.1.1.rowSite side s.1.2 (s.idx side)

def BankSite.rows (side : Bool) (s : BankSite) :=
  (groupMode s.1.1.a s.1.1.d side s.1.2).requests.map Request.file

private theorem BankSite.size (side : Bool) (s : BankSite) :
    (s.rows side).length=moreInput side s.1+1 := by
  unfold BankSite.rows groupMode moreInput
  simp only [List.length_map]
  exact (s.1.1.more_fit side s.1.2).symm

def BankSite.seek (side : Bool) (s : BankSite) : NativeModeFrameSeek.Job :=
  ⟨s.1.1.a.file,s.rows side,Fin.cast (s.size side).symm (s.idx side)⟩

private theorem BankSite.seek_exact (side : Bool) (s : BankSite) :
    (s.seek side).out=(s.rowSite side).req.file := by
  unfold NativeModeFrameSeek.Job.out BankSite.seek BankSite.rows groupMode BankSite.rowSite
    Mode.rowSite Mode.slot Mode.groupList
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

def BankSite.word (side : Bool) (s : BankSite) :=
  stamp (List.ofFn (TrackedLocalCall.key (moreInput side s.1) (s.idx side).val))
    (s.rowSite side).output

set_option maxHeartbeats 1200000 in
theorem actual_mode_stamp (side : Bool) :
    Computes (BankSite.src side) (BankSite.word side) := by
  let src := BankSite.src side
  let p := copy src
  have n : Prints src (fun s=>tally (moreInput side s.1+1)) := by
    apply p.first.first.first.congr
    intro s
    rw [show moreInput side s.1+1=s.1.1.a.J from s.1.1.group_count side s.1.2]
    rfl
  have more_ : Prints src (fun s=>tally (moreInput side s.1)) := by
    apply ((n.both (constant src [true])).then_
      (difference (fun s : BankSite=>tally (moreInput side s.1+1)) (fun _=>[true]))).congr
    intro s
    simp [tally]
  have at_ : Prints src (fun s=>tally (s.idx side).val) :=
    ActualPascal.smaller (n:=fun s : BankSite=>moreInput side s.1) (a:=fun s : BankSite=>s.2) more_ p.second
  have seek_input : Prints src (fun s=>(s.seek side).file) := (at_.both p.first)
  have selectRow := (seek_input.computes.then_ (NativeModeFrameSeek.measured_row_at.reindex (BankSite.seek side))).congr
    (BankSite.seek_exact side)
  have row_src : Computes src (fun s=>(s.rowSite side).src) := p.first.computes.both selectRow
  have payload := row_src.then_ ((actual_descriptor_row side).reindex (BankSite.rowSite side))
  have key := PascalFrame.cut n at_ (fun s=>Nat.le_of_lt_succ (s.idx side).isLt)
  exact (key.computes.both payload).then_
    (annotated (fun s : BankSite=>List.ofFn (TrackedLocalCall.key (moreInput side s.1) (s.idx side).val))
      (fun s=>(s.rowSite side).output)).computes

theorem actual_mode_bank (side : Bool) :
    Computes (groupInput side)
    (fun s=>(s.1.group side s.2 (fun _=>false)).bank) := by
  let src := groupInput side
  let p := copy src
  have n : Prints src (fun s=>tally (moreInput side s+1)) := by
    apply p.first.first.congr
    intro s
    rw [show moreInput side s+1=s.1.a.J from s.1.group_count side s.2]
    rfl
  have more_ : Prints src (fun s=>tally (moreInput side s)) := by
    apply ((n.both (constant src [true])).then_
      (difference (fun s : GroupInput=>tally (moreInput side s+1)) (fun _=>[true]))).congr
    intro s
    simp [tally]
  have run := gather src (moreInput side) (fun s j=>BankSite.word side (s,j)) (actual_mode_stamp side)
  apply ((more_.both p).computes.then_ run).congr
  intro s
  unfold gathered Group.bank Group.frames book
  rw [← List.map_coe_finRange]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have e : BankSite.idx side (s,i.val)=i := by
    apply Fin.ext
    exact min_eq_right (Nat.le_of_lt_succ i.isLt)
  unfold BankSite.word BankSite.rowSite
  rw [e,physical_native_row s.1 side s.2 (fun _=>false) i]
  rfl

#print axioms actual_mode_stamp
#print axioms actual_mode_bank
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false






set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open NativeDescriptorMonomials (segment segmentPlan)

def concrete_wire_selector : RawMenu.Job segmentPlan :=
  ⟨1, [(0,0),(1,3),(2,2)]⟩

example : concrete_wire_selector.out = [true,true,true,false,false] := by
  rfl

noncomputable def zero_mode : Mode :=
  ⟨⟨⟨0,[]⟩,1,by decide⟩,fun _=>0,fun _=>Nat.zero_le _⟩

noncomputable def zero_case : GroupInput := ⟨zero_mode,⟨0,by decide⟩⟩

/-- The true one-group descriptor request is nonempty even if the source
has no incidences and its compact graph has no remaining wires. -/
example : (groupMode zero_mode.a zero_mode.d false zero_case.2).requests.length=1 := by
  simp [groupMode,group_indices_order,zero_mode]

#check @Mode.mk
#check @RowSite.mk
#check @actual_mode_bank
#check @restriction_physical
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Base Request Slot Wires selection sAt)
open RawMenu (Plan collect)
open NativeBlockGroup (Group)
open NativeDescriptorMonomials (groupOrdered rightGroupOrdered)
open scoped BigOperators

def originalPlan (_side : Bool) : Plan Base where
  Elem _ := Request
  base := Base.file
  field _ := Request.file
  out a r := tally (selection a r).b.Ngh
  default _ := ⟨0,0,0⟩

theorem original_step (side : Bool) : Computes (originalPlan side).raw
    (fun u : Σ a : Base,(originalPlan side).Elem a=>(originalPlan side).out u.1 u.2) := by
  let f := fun u : Σ a : Base,(originalPlan side).Elem a=>(plan side).out u.1 u.2
  let p := copy f
  exact (prints_row side).then_ p.first.second.first.computes

def totalOriginal (a : Base) (rs : List Request) :=
  (rs.map (fun r=>(selection a r).b.Ngh)).sum

theorem total_tally (a : Base) (rs : List Request) :
    rs.flatMap (fun r=>tally (selection a r).b.Ngh) = tally (totalOriginal a rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,ih]
    simp only [totalOriginal,List.map_cons,List.sum_cons,tally,List.replicate_append_replicate]

theorem actual_mode_original_width (side : Bool) :
    Computes (groupInput side)
      (fun s=>tally (totalOriginal s.1.a (groupMode s.1.a s.1.d side s.2).requests)) := by
  let u := fun s : GroupInput =>
    (⟨s.1.a,(groupMode s.1.a s.1.d side s.2).requests⟩ : RawMenu.Job (originalPlan side))
  apply ((collect (originalPlan side) (constant Base.file (Request.file ⟨0,0,0⟩))
    (original_step side)).reindex u).congr
  intro s
  exact total_tally _ _

theorem total_original_slots (m : Mode) (side : Bool) (g : Fin m.a.J) :
    totalOriginal m.a (groupMode m.a m.d side g).requests =
      ((m.groupList side g).map (fun q=>(sAt m.a m.d q).b.Ngh)).sum := by
  unfold totalOriginal groupMode Mode.groupList
  rw [List.map_map]
  rfl

/-- The authentic list of original incidence positions, not the compact
rank-word width, determines the local output mask's dimension. -/
theorem total_original_shared (m : Mode) (side : Bool) (g : Fin m.a.J) :
    totalOriginal m.a (groupMode m.a m.d side g).requests =
      (if side then rightGroupOrdered (selection m.a ⟨0,g.val,0⟩).b
         else groupOrdered (selection m.a ⟨g.val,0,0⟩).b).length := by
  rw [total_original_slots]
  unfold Mode.groupList
  rw [group_indices_order,List.map_map]
  cases side with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    unfold groupOrdered
    rw [List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    exact (NativeBucket.ordered_count _).symm
  | true =>
    simp only [if_true]
    unfold rightGroupOrdered
    rw [List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    exact (NativeBucket.ordered_count _).symm

theorem fin_list_sum (n : Nat) (f : Fin n→Nat) :
    ((List.finRange n).map f).sum=∑ i : Fin n,f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,Fin.sum_univ_succ]
    rw [ih]
    rfl

theorem group_total_width (m : Mode) (side : Bool) (g : Fin m.a.J)
    (x : Wires m.a m.d→Bool) :
    (m.group side g x).totalWidth =
      totalOriginal m.a (groupMode m.a m.d side g).requests := by
  rw [total_original_slots]
  let l := m.groupList side g
  let f := fun q : Slot m.a=>(sAt m.a m.d q).b.Ngh
  change (∑ i : Fin (m.more side g+1), f (m.slot side g i))=(l.map f).sum
  have E : (l.map f).sum=(((List.finRange l.length).map (f ∘ l.get)).sum) := by
    rw [← List.map_map,List.finRange_map_get]
  rw [E,fin_list_sum]
  apply Fintype.sum_equiv (finCongr (m.more_fit side g))
  intro i
  rfl

theorem actual_mode_group_width (side : Bool) :
    Computes (groupInput side)
      (fun s=>tally (s.1.group side s.2 (fun _=>false)).totalWidth) :=
  (actual_mode_original_width side).congr
    (fun s=>(congrArg tally (group_total_width s.1 side s.2 (fun _=>false))).symm)

#print axioms group_total_width
#print axioms actual_mode_group_width
#print axioms actual_mode_original_width
#print axioms total_original_slots
#print axioms total_original_shared
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Wires selection)
open NativeDescriptorMonomials (NonemptyGroup RightNonempty groupOrdered rightGroupOrdered)
open NativeBlockGroup (Group)

def leftSourceBucket (s : GroupInput) : NativeBucket.Job :=
  (selection s.1.a ⟨s.2.val,0,0⟩).b

def rightSourceBucket (s : GroupInput) : NativeBucket.Job :=
  (selection s.1.a ⟨0,s.2.val,0⟩).b

theorem leftOriginalCount (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) :
    (groupOrdered (leftSourceBucket s)).length=(s.1.group false s.2 x).totalWidth := by
  rw [group_total_width,total_original_shared]
  rfl

theorem rightOriginalCount (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) :
    (rightGroupOrdered (rightSourceBucket s)).length=(s.1.group true s.2 x).totalWidth := by
  rw [group_total_width,total_original_shared]
  rfl

def rightData (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p ell : Nat)
    (h : 0<(rightSourceBucket s).varsBlock.set.card) : NativeGroupedVariable.Job :=
  let a : RightNonempty := ⟨rightSourceBucket s,h⟩
  ⟨s.1.group true s.2 x,a.more+1,
    fun i=>a.v (Fin.cast (rightOriginalCount s x).symm i),p,ell⟩

def leftItem (s : GroupInput) (x : Wires s.1.a s.1.d→Bool)
    (h : 0<(leftSourceBucket s).rowsBlock.set.card) (i : Fin ((NonemptyGroup.mk (leftSourceBucket s) h).more+1)) :
    NativeTestProjection.Item ((s.1.group false s.2 x).totalWidth) :=
  let a : NonemptyGroup := ⟨leftSourceBucket s,h⟩
  let item := (a.item i).item
  have dim : (a.item i).payload.group.length=(s.1.group false s.2 x).totalWidth := by
    change ((groupOrdered (leftSourceBucket s)).map (fun e=>(e.1,e.2.val))).length=_
    rw [List.length_map]
    exact leftOriginalCount s x
  dim ▸ item

def leftData (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p d Y : Nat)
    (h : 0<(leftSourceBucket s).rowsBlock.set.card)
    (fits : ∀ i,(leftItem s x h i).terms.length≤Y) : NativeGroupedTests.Job :=
  ⟨s.1.group false s.2 x,(NonemptyGroup.mk (leftSourceBucket s) h).more,p,d,Y,
    leftItem s x h,fits⟩

#print axioms leftOriginalCount
#print axioms rightOriginalCount
#print axioms leftData
#print axioms rightData
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open Menu (Wires)
open NativeDescriptorMonomials (rightGroupOrdered endpoint_right)

theorem empty_right_width (s : GroupInput) (x : Wires s.1.a s.1.d→Bool)
    (h : (rightSourceBucket s).varsBlock.set.card=0) :
    (s.1.group true s.2 x).totalWidth=0 := by
  rw [←rightOriginalCount]
  have he := Finset.card_eq_zero.mp h
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he'
  have z := endpoint_right (rightSourceBucket s) e he'
  simp [he] at z

def rightDataEmpty (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p ell : Nat)
    (h : (rightSourceBucket s).varsBlock.set.card=0) : NativeGroupedVariable.Job :=
  ⟨s.1.group true s.2 x,0,fun e=>Fin.elim0 (Fin.cast (empty_right_width s x h) e),p,ell⟩

def leftDataEmpty (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p d Y : Nat) :
    NativeGroupedTests.Job :=
  ⟨s.1.group false s.2 x,0,p,d,Y,fun _=>NativeEmptyGroup.item _,fun _=>Nat.zero_le _⟩

theorem empty_right_bank (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p ell : Nat)
    (h : (rightSourceBucket s).varsBlock.set.card=0) :
    (rightDataEmpty s x p ell h).bank=[] := by
  unfold rightDataEmpty NativeGroupedVariable.Job.bank VariableLocalCall.fibers
  simp [MonomialScan.query,Query.bank,NativeMoment.blocks]

theorem empty_left_book (s : GroupInput) (x : Wires s.1.a s.1.d→Bool) (p d Y : Nat) :
    book (leftDataEmpty s x p d Y).script.frames =
      NativeEmptyGroup.staticBook (s.1.group false s.2 x).totalWidth := by
  exact NativeEmptyGroup.exact_book _ _ _ _ _

#print axioms empty_right_width
#print axioms empty_right_bank
#print axioms empty_left_book
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeModeJetResponse
open Paper7 PermissionCoordinateInput

private theorem bits_zero (p : Nat) : lowBits p 0 = List.replicate p false := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [lowBits,List.replicate_succ] using congrArg (List.cons false) ih

private theorem encode_zero (p : Nat) :
    NativeBinary.encode p (0 : Coeff p) = List.replicate p false := by
  rw [NativeBinary.encode,ZMod.val_zero,NativeBinary.low_digits,←lowBits_matches_native,bits_zero]

theorem zero_response (p ell : Nat) :
    words p ell (finiteReads p ell (0:Jet p ell))=List.replicate (p*ell) false := by
  have h : TinySign.scalar p ell 0=0 := by simp [TinySign.scalar]
  rw [← h,TinySign.scalar_words]
  cases ell with
  | zero => simp
  | succ ell =>
    simp only [Nat.succ_ne_zero,if_false,encode_zero,Nat.succ_sub_one,List.replicate_append_replicate]
    congr 1
    rw [Nat.mul_succ,Nat.mul_comm ell p,Nat.add_comm]

def leftValue (a : NativeGroupedTests.Job) : Jet a.p (a.d+1) :=
  if a.valid then a.script.exactJob.value else 0

theorem left_response (a : NativeGroupedTests.Job) :
    a.out=words a.p (a.d+1) (finiteReads a.p (a.d+1) (leftValue a)) := by
  by_cases h : a.valid=true
  · simp only [NativeGroupedTests.Job.out,leftValue,h,if_true,IsolatedProduct.Job.out]
    rfl
  · simp [NativeGroupedTests.Job.out,leftValue,h,NativeGroupedTests.Job.zero,zero_response]

def rightValue (a : NativeGroupedVariable.Job) : Jet a.p a.ell :=
  if a.valid then (2:Jet a.p a.ell)^(a.n-(a.task.S.image a.v).card) else 0

theorem right_response (a : NativeGroupedVariable.Job) :
    a.out=words a.p a.ell (finiteReads a.p a.ell (rightValue a)) := by
  by_cases h:a.valid=true
  · simp only [NativeGroupedVariable.Job.out,rightValue,h,if_true,VariableLocalCall.Input.out]
    rfl
  · simp [NativeGroupedVariable.Job.out,rightValue,h,NativeGroupedVariable.Job.zero,zero_response]

#print axioms zero_response
#print axioms left_response
#print axioms right_response
end SharpETH.Compact.NativeModeJetResponse



set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files

/-- Measured exact compact decoder bank directly from the full physical
mode and the vertex ordinal, with no supplied per-vertex request stream. -/
theorem actual_mode_bank_from_whole (side : Bool) :
    Computes (fun u=>(modeGroupPrep side u).src)
      (fun u=>(u.1.group side u.2 (fun _=>false)).bank) :=
  (actual_group_requests side).then_ (actual_mode_bank side)

#print axioms actual_mode_bank_from_whole
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Wires)
open NativeIncidenceEnvelope (Query rowFrames)
open NativeHighTerm (mask)
open NativeSupportNormalize (records records_cons pair_cat)
open NativeDescriptorMonomials (NonemptyGroup transportTerms)
open SharpUpper.Canonical (serial pair_length)

private theorem plen (u v : List Bool) : (pair u v).length=2*u.length+1+v.length :=
  pair_length u v

theorem term_records_bound {n : Nat} (r : List (Finset (Fin n))) :
    r.length≤(records r).length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [records_cons,plen]
    simp only [List.length_cons]
    omega

theorem member_row_bound {n : Nat} (r : List (Finset (Fin n)))
    (rs : List (List (Finset (Fin n)))) (h : r∈rs) :
    r.length≤(rowFrames rs).length := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    have frame_eq : rowFrames (a::rs)=pair (records a) (rowFrames rs) := by
      simp [rowFrames,serial,pair_cat]
    rw [frame_eq,plen]
    rcases List.mem_cons.mp h with e|m
    · have L := term_records_bound a
      subst r
      omega
    · have L := ih m
      omega

theorem query_term_bound (a : Query) (i : Fin a.rows.length) :
    (a.rows.get i).length≤a.input.length := by
  have h := member_row_bound (a.rows.get i) a.rows (List.get_mem ..)
  change _≤(pair (tally a.n) (rowFrames a.rows)).length
  rw [plen]
  omega

theorem item_transport_len {n m : Nat} (h : n=m) (z : NativeTestProjection.Item n) :
    (show NativeTestProjection.Item m from h ▸ z).terms.length=z.terms.length := by
  cases h
  rfl

theorem term_transport_len {n m : Nat} (h : n=m) (z : List (Finset (Fin n))) :
    (transportTerms h z).length=z.length := by
  cases h
  rfl

theorem measured_terms_fit (s : GroupInput) (x : Wires s.1.a s.1.d→Bool)
    (h : 0<(leftSourceBucket s).rowsBlock.set.card)
    (i : Fin ((NonemptyGroup.mk (leftSourceBucket s) h).more+1)) :
    (leftItem s x h i).terms.length≤s.1.a.q.input.length := by
  unfold leftItem
  rw [item_transport_len]
  let a : NonemptyGroup := ⟨leftSourceBucket s,h⟩
  let row := a.item i
  change row.item.terms.length≤_
  unfold NativeDescriptorMonomials.Member.item NativeDescriptorMonomials.Payload.item
  change (transportTerms _ _).length≤_
  rw [term_transport_len,List.length_map]
  exact query_term_bound s.1.a.q row.i

#print axioms query_term_bound
#print axioms measured_terms_fit
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.OwnerFile
open Menu (Wires wirePairs left right)
open NativeVertexIngress (Packet)
open Paper7.NativeDfsLeaf (rowEntry)
open NativeBlockGroup (Group)

structure Environment where
  m : Mode
  s : Nat
  delta : Nat
  p : Nat
  d : Nat

def Environment.shape (a : Environment) (descriptor : List Bool) : OriginalGraph :=
  ⟨(wirePairs a.m.a a.m.d).length,a.m.a.J,a.m.a.J,left a.m.a a.m.d,right a.m.a a.m.d,
    fun _=>false,fun _=>false,a.s,a.delta,a.p,a.d+1,descriptor⟩

def Environment.inp (a : Environment) (i : Fin a.m.a.J) : GroupInput := ⟨a.m,i⟩

def Environment.leftJob (a : Environment) (i : Fin a.m.a.J)
    (x : Wires a.m.a a.m.d→Bool) : NativeGroupedTests.Job :=
  let s := a.inp i
  let Y := a.m.a.q.input.length
  if h : 0<(leftSourceBucket s).rowsBlock.set.card then
    leftData s x a.p a.d Y h (measured_terms_fit s x h)
  else leftDataEmpty s x a.p a.d Y

def Environment.rightJob (a : Environment) (i : Fin a.m.a.J)
    (x : Wires a.m.a a.m.d→Bool) : NativeGroupedVariable.Job :=
  let s := a.inp i
  if h : 0<(rightSourceBucket s).varsBlock.set.card then rightData s x a.p (a.d+1) h
  else rightDataEmpty s x a.p (a.d+1) (Nat.eq_zero_of_not_pos h)

def Environment.data (a : Environment) (x : Wires a.m.a a.m.d→Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) : NativeVertexCall.Data :=
  Fin.addCases (fun z=>.inl (a.leftJob z x)) (fun z=>.inr (a.rightJob z x)) i

def Environment.leftPacket (a : Environment) (i : Fin a.m.a.J) : Packet :=
  let L := a.leftJob i (fun _=>false)
  ⟨false,L.g.n,L.g.bank,L.config⟩
def rightConfig (q : NativeGroupedVariable.Job) : List Bool :=
  pair (tally q.g.totalWidth) (pair q.bank (pair (tally q.p) (tally q.ell)))
def Environment.rightPacket (a : Environment) (i : Fin a.m.a.J) : Packet :=
  let R := a.rightJob i (fun _=>false)
  ⟨true,R.g.n,R.g.bank,rightConfig R⟩

def Environment.table (a : Environment) (i : Fin (a.m.a.J+a.m.a.J)) : Packet :=
  Fin.addCases a.leftPacket a.rightPacket i
def Environment.descriptor (a : Environment) :=
  NativeVertexIngress.book_for (a.shape []) a.table
def Environment.graph (a : Environment) : OriginalGraph := a.shape a.descriptor

theorem sealed (a : Environment) :
    a.graph.descriptor=NativeVertexIngress.book_for a.graph a.table := rfl

theorem left_packet_literal (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d→Bool) :
    (a.leftPacket i).request (a.m.groupWord false i x)=(a.leftJob i x).source := by
  by_cases h : 0<(leftSourceBucket (a.inp i)).rowsBlock.set.card
  · simp only [Environment.leftPacket,Environment.leftJob,dif_pos h]
    rfl
  · simp only [Environment.leftPacket,Environment.leftJob,dif_neg h]
    rfl

theorem right_packet_literal (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d→Bool) :
    (a.rightPacket i).request (a.m.groupWord true i x)=(a.rightJob i x).source := by
  by_cases h : 0<(rightSourceBucket (a.inp i)).varsBlock.set.card
  · simp only [Environment.rightPacket,Environment.rightJob,dif_pos h]
    rfl
  · simp only [Environment.rightPacket,Environment.rightJob,dif_neg h]
    rfl

theorem actual_ports_left (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d→Bool)
    (f : Fin (a.graph.V+a.graph.H)→List Bool→Jet a.graph.p a.graph.ell) :
    NativeVertexCall.queryWord a.graph f x (Fin.castAdd a.m.a.J i)=a.m.groupWord false i x := by
  have h := combined_port (localJob a.graph f).geom (fun _ bits=>bits) x (Fin.castAdd a.m.a.J i)
  change rowEntry a.graph.x a.graph.y (fun _ bits=>bits) (fun _ bits=>bits) x
      (Fin.castAdd a.m.a.J i) = NativeVertexCall.queryWord a.graph f x (Fin.castAdd a.m.a.J i) at h
  rw [←h]
  change Fin.addCases (motive := fun _ => List Bool) (fun j : Fin a.m.a.J=>NativeDfsLeaf.selected false a.graph.x a.graph.y j.val x)
    (fun j : Fin a.m.a.J=>NativeDfsLeaf.selected true a.graph.x a.graph.y j.val x)
    (Fin.castAdd a.m.a.J i) = _
  rw [Fin.addCases_left]
  exact NativeDfsLeaf.left_ports a.graph.x a.graph.y i x

theorem actual_ports_right (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d→Bool)
    (f : Fin (a.graph.V+a.graph.H)→List Bool→Jet a.graph.p a.graph.ell) :
    NativeVertexCall.queryWord a.graph f x (Fin.natAdd a.m.a.J i)=a.m.groupWord true i x := by
  have h := combined_port (localJob a.graph f).geom (fun _ bits=>bits) x (Fin.natAdd a.m.a.J i)
  change rowEntry a.graph.x a.graph.y (fun _ bits=>bits) (fun _ bits=>bits) x
      (Fin.natAdd a.m.a.J i) = NativeVertexCall.queryWord a.graph f x (Fin.natAdd a.m.a.J i) at h
  rw [←h]
  change Fin.addCases (motive := fun _ => List Bool) (fun j : Fin a.m.a.J=>NativeDfsLeaf.selected false a.graph.x a.graph.y j.val x)
    (fun j : Fin a.m.a.J=>NativeDfsLeaf.selected true a.graph.x a.graph.y j.val x)
    (Fin.natAdd a.m.a.J i) = _
  rw [Fin.addCases_right]
  exact NativeDfsLeaf.right_ports a.graph.x a.graph.y i x

/-- Literal packet field of the proposed D1 Layout, before proving that
the native Jet values reconstruct the required count. -/
theorem actual_packet_field (a : Environment) (x : Wires a.m.a a.m.d→Bool)
    (f : Fin (a.graph.V+a.graph.H)→List Bool→Jet a.graph.p a.graph.ell)
    (i : Fin (a.m.a.J+a.m.a.J)) :
    (a.table i).side::(a.table i).request (NativeVertexCall.queryWord a.graph f x i) =
      (a.data x i).side::(a.data x i).raw := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [Environment.table,Environment.data,Fin.addCases_left,actual_ports_left]
    rw [left_packet_literal]
    rfl
  · simp only [Environment.table,Environment.data,Fin.addCases_right,actual_ports_right]
    rw [right_packet_literal]
    rfl

#print axioms sealed
#print axioms left_packet_literal
#print axioms right_packet_literal
#print axioms actual_ports_left
#print axioms actual_ports_right
#print axioms actual_packet_field
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false
namespace SharpETH.Compact.NativeModeDeterministic
open Paper7 NativeDfsControl CircuitLanguages
open CircuitLanguages.Preparation Relativized ReductionLanguages
open WordSimulation.MultiTape Sequential

private theorem word_cells (xs ys : List Bool)
    (h : ∀ (z : ℤ) (b : Fin 2),
      RawWriter.sourceCell (Fields.word xs) z b=RawWriter.sourceCell (Fields.word ys) z b) :
    xs=ys := by
  have grow (l r : List Bool) (hlr : l.length<r.length)
      (ch : RawWriter.sourceCell (Fields.word l) (l.length:ℤ) 1=
        RawWriter.sourceCell (Fields.word r) (l.length:ℤ) 1) : False := by
    have l0 : RawWriter.sourceCell (Fields.word l) (l.length:ℤ) 1=false :=
      Counter.after_cell (Fields.word l)
    have r1 : RawWriter.sourceCell (Fields.word r) (l.length:ℤ) 1=true :=
      (Counter.at_cell (Fields.word r) l.length hlr).2
    rw [l0,r1] at ch
    contradiction
  have w : xs.length=ys.length :=
    le_antisymm
      (le_of_not_gt (fun g=>grow ys xs g (h _ _).symm))
      (le_of_not_gt (fun g=>grow xs ys g (h _ _)))
  apply List.ext_getElem w
  intro n hn hm
  simpa [RawWriter.sourceCell, Fields.word, hn, hm] using h (n:ℤ) 0

theorem same_result {D : Decider} {o : Fin D.k} {input x y : List Bool}
    {t s B C : Nat}
    (u : FileCall.Returns D o (Fields.word input) (Fields.word x) t B)
    (v : FileCall.Returns D o (Fields.word input) (Fields.word y) s C) :
    x=y := by
  let I := D.initial (Fields.word input)
  have once : run D.machine I (t+s) = run D.machine I t :=
    (Sequential.run_add ..).trans (halted_run _ _ u.1 s)
  have twice : run D.machine I (s+t) = run D.machine I s :=
    (Sequential.run_add ..).trans (halted_run _ _ v.1 t)
  have eq := once.symm.trans ((congrArg (run D.machine I) (Nat.add_comm t s)).trans twice)
  apply word_cells
  intro z b
  exact (u.2.2.1 z b).symm.trans ((congrArg (fun e=>e.tape o z b) eq).trans (v.2.2.1 z b))

theorem vertex_same_result (a b : NativeVertexCall.Input) (h : a.src=b.src) :
    a.out=b.out := by
  obtain ⟨D,o,_K,_k,run⟩ := NativeVertexCall.executes
  obtain ⟨t,_,u⟩ := run a
  obtain ⟨s,_,v⟩ := run b
  rw [h] at u
  exact same_result u v

#print axioms same_result
#print axioms vertex_same_result
end SharpETH.Compact.NativeModeDeterministic



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive PermissionCoordinateInput
open Menu (Wires)
open NativeModeJetResponse (leftValue rightValue left_response right_response)

def retypeJet {p e q f : Nat} (hp : p=q) (he : e=f) (v : Jet p e) :
    Jet q f := (hp ▸ he ▸ v)

theorem read_retyped {p e q f : Nat} (hp : p=q) (he : e=f) (v : Jet p e) :
    words q f (finiteReads q f (retypeJet hp he v))=words p e (finiteReads p e v) := by
  cases hp
  cases he
  rfl

theorem left_dims (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d → Bool) :
    (a.leftJob i x).p=a.p ∧ (a.leftJob i x).d+1=a.d+1 := by
  unfold Environment.leftJob
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

theorem right_dims (a : Environment) (i : Fin a.m.a.J) (x : Wires a.m.a a.m.d → Bool) :
    (a.rightJob i x).p=a.p ∧ (a.rightJob i x).ell=a.d+1 := by
  unfold Environment.rightJob
  dsimp only
  split <;> exact ⟨rfl,rfl⟩
def Environment.dataValue (a : Environment) (x : Wires a.m.a a.m.d → Bool) :
    Fin (a.m.a.J+a.m.a.J) → Jet a.p (a.d+1) :=
  Fin.addCases
    (fun j=>retypeJet (left_dims a j x).1 (left_dims a j x).2 (leftValue (a.leftJob j x)))
    (fun j=>retypeJet (right_dims a j x).1 (right_dims a j x).2 (rightValue (a.rightJob j x)))

theorem known_response (a : Environment) (x : Wires a.m.a a.m.d → Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) :
    (a.data x i).out =
      words a.graph.p a.graph.ell (finiteReads a.graph.p a.graph.ell (a.dataValue x i)) := by
  change (a.data x i).out=words a.p (a.d+1) (finiteReads a.p (a.d+1) (a.dataValue x i))
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [Environment.data,Environment.dataValue,Fin.addCases_left]
    rw [read_retyped]
    exact left_response _
  · simp only [Environment.data,Environment.dataValue,Fin.addCases_right]
    rw [read_retyped]
    exact right_response _

def Environment.ports (a : Environment) (x : Wires a.m.a a.m.d → Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) :=
  NativeVertexCall.queryWord a.graph (fun _ _=>0) x i

theorem ports_independent (a : Environment) (x : Wires a.m.a a.m.d → Bool)
    (i : Fin (a.m.a.J+a.m.a.J))
    (f : Fin (a.graph.V+a.graph.H) → List Bool → Jet a.graph.p a.graph.ell) :
    NativeVertexCall.queryWord a.graph f x i = a.ports x i := rfl

def Environment.callback (a : Environment) (x : Wires a.m.a a.m.d → Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) : NativeVertexCall.Input :=
  ⟨⟨a.graph,a.table,i,a.ports x i,sealed a⟩, a.data x i,
    actual_packet_field a x (fun _ _=>0) i⟩

/-- Paper semantics assigns a value only to actually reachable native
port words. The choice is not executed: determinism of the actual same
compiled callback proves equality of every extension's returned bytes. -/
def Environment.localEval (a : Environment) (i : Fin (a.m.a.J+a.m.a.J)) (w : List Bool) :
    Jet a.p (a.d+1) :=
  @dite (Jet a.p (a.d+1)) (∃ x : Wires a.m.a a.m.d → Bool,a.ports x i=w)
    (Classical.propDecidable _) (fun h=>a.dataValue (Classical.choose h) i) (fun _=>0)

theorem actual_local_semantic (a : Environment) (x : Wires a.m.a a.m.d → Bool)
    (i : Fin (a.m.a.J+a.m.a.J)) :
    (a.data x i).out = words a.graph.p a.graph.ell
      (finiteReads a.graph.p a.graph.ell
        (a.localEval i (NativeVertexCall.queryWord a.graph a.localEval x i))) := by
  rw [ports_independent]
  let h : ∃ y : Wires a.m.a a.m.d → Bool,a.ports y i=a.ports x i := ⟨x,rfl⟩
  unfold Environment.localEval
  rw [dif_pos h]
  let y := Classical.choose h
  have eq : (a.callback x i).src=(a.callback y i).src := by
    change NativeDfsControl.Files.pair a.graph.descriptor
      (NativeDfsControl.Files.pair (CircuitEncoding.Code.field a.graph.width i.val) (a.ports x i)) =
        NativeDfsControl.Files.pair a.graph.descriptor
          (NativeDfsControl.Files.pair (CircuitEncoding.Code.field a.graph.width i.val) (a.ports y i))
    rw [show a.ports y i=a.ports x i from Classical.choose_spec h]
  exact (NativeModeDeterministic.vertex_same_result (a.callback x i) (a.callback y i) eq).trans
    (known_response a y i)

def layout_of_limit (a : Environment) (q : Nat)
    (bound : ∀ x i,(a.data x i).n≤q) :
    NativeVertexCall.Layout a.graph a.localEval q where
  table := a.table
  sealed := sealed a
  data := a.data
  packet x i := actual_packet_field a x a.localEval i
  semantic x i := actual_local_semantic a x i
  limit := bound

#print axioms known_response
#print axioms ports_independent
#print axioms actual_local_semantic
#print axioms layout_of_limit
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

