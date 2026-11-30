import NativeModeABI
import NativeDescriptorKeyedBook
import NativeEmptyGroup

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open NativeDescriptorMonomials (rightGroupRaw RightNonempty right_count true_right_bank)
open NativeVertexIngress (Packet)
open Menu (Wires)

theorem right_fiber_cast {N M A : Nat} (h : N=M) (v : Fin N → Fin A) :
    (MonomialScan.query (VariableLocalCall.fibers (fun i : Fin M=>v (Fin.cast h.symm i))) ∅).bank =
    (MonomialScan.query (VariableLocalCall.fibers v) ∅).bank := by
  cases h
  rfl

abbrev SideSite := Σ a : Environment, Fin a.m.a.J

def SideSite.group (s : SideSite) : GroupInput := s.1.inp s.2

def SideSite.source (side : Bool) (s : SideSite) :=
  pair (pair (tally s.1.p) (tally s.1.d)) ((modeGroupPrep side s.group).src)

theorem right_actual_mode_width :
    Computes (SideSite.source true)
      (fun s=>tally (s.1.rightJob s.2 (fun _=>false)).g.totalWidth) := by
  let src := SideSite.source true
  let raw := (copy src).second
  have req := (actual_group_requests true).reindex SideSite.group
  have step := (actual_mode_group_width true).reindex SideSite.group
  apply (raw.computes.then_ (req.then_ step)).congr
  intro s
  unfold Environment.rightJob
  dsimp only [SideSite.group, Function.comp_apply]
  by_cases h : 0<(rightSourceBucket (s.1.inp s.2)).varsBlock.set.card
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    rfl

theorem right_actual_mode_bank :
    Computes (SideSite.source true)
      (fun s=>(s.1.rightJob s.2 (fun _=>false)).g.bank) := by
  let src := SideSite.source true
  let raw := (copy src).second
  apply (raw.computes.then_ ((actual_mode_bank_from_whole true).reindex SideSite.group)).congr
  intro s
  unfold Environment.rightJob
  dsimp only [SideSite.group, Function.comp_apply]
  by_cases h : 0<(rightSourceBucket (s.1.inp s.2)).varsBlock.set.card
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    rfl

set_option maxHeartbeats 5000000 in
/-- An actual right-side static packet from the genuine whole-mode
frame and the original right-group ordinal. It generates the compact
decoder archive, original-width tally, and original variable fiber
table. Isolated variables and the genuinely empty group are kept. -/
theorem actual_right_packet (default : RightNonempty) :
    Computes (SideSite.source true) (fun s=>(s.1.rightPacket s.2).bytes) := by
  let src := SideSite.source true
  let all := copy src
  let r := all.second
  let gr := fun s : SideSite=>rightSourceBucket s.group
  have q : Prints src (rightGroupRaw ∘ gr) :=
    (r.first.second.first.both r.first.first).both r.first.second.second
  have size := q.computes.then_ (right_count.reindex gr)
  let raw := fun s : SideSite=>
    pair (tally (gr s).varsBlock.set.card) (rightGroupRaw (gr s))
  have base : Computes src raw := size.both q.computes
  let fiber := fun s : SideSite=>(s.1.rightJob s.2 (fun _=>false)).bank
  let ghost := fun s : SideSite=>
    if h : 0<(gr s).varsBlock.set.card then (⟨gr s,h⟩ : RightNonempty) else default
  let src' := fun s : SideSite=>rightGroupRaw (ghost s).b
  let u := copy raw
  have guard : Prints raw src' := by
    apply (u.first.ifEmpty (constant raw (rightGroupRaw default.b)) u.second).congr
    intro s
    change (if (tally (gr s).varsBlock.set.card).length=0
      then rightGroupRaw default.b else rightGroupRaw (gr s)) = rightGroupRaw (ghost s).b
    by_cases h : 0<(gr s).varsBlock.set.card
    · have nz : (tally (gr s).varsBlock.set.card).length≠0 := by
        simp [tally,Nat.ne_of_gt h]
      rw [if_neg nz,show ghost s=⟨gr s,h⟩ from dif_pos h]
    · have hz : (tally (gr s).varsBlock.set.card).length=0 := by
        simp [tally,Nat.eq_zero_of_not_pos h]
      rw [if_pos hz,show ghost s=default from dif_neg h]
  let candidate := fun s : SideSite=>(MonomialScan.query (VariableLocalCall.fibers (ghost s).v) ∅).bank
  have guess := (guard.computes.then_ (true_right_bank.reindex ghost))
  let out := fun s : SideSite=>pair (tally (gr s).varsBlock.set.card) (candidate s)
  have paired : Computes raw out := u.first.computes.both guess
  have bank : Computes src fiber := by
    apply ((base.then_ paired).then_ (((copy out).first.ifEmpty
      (constant out []) (copy out).second).computes)).congr
    intro s
    change (if (tally (gr s).varsBlock.set.card).length=0 then []
      else candidate s) = fiber s
    by_cases h : 0<(gr s).varsBlock.set.card
    · have nz : (tally (gr s).varsBlock.set.card).length≠0 := by simp [tally,Nat.ne_of_gt h]
      rw [if_neg nz]
      unfold fiber Environment.rightJob
      dsimp only
      have h' : 0<(rightSourceBucket (s.1.inp s.2)).varsBlock.set.card := h
      rw [dif_pos h']
      let g : RightNonempty := ⟨gr s,h⟩
      change (MonomialScan.query (VariableLocalCall.fibers (ghost s).v) ∅).bank = _
      rw [show ghost s=g from dif_pos h]
      exact (right_fiber_cast (rightOriginalCount s.group (fun _=>false)) g.v).symm
    · have hz := Nat.eq_zero_of_not_pos h
      have z : (tally (gr s).varsBlock.set.card).length=0 := by simp [tally,hz]
      rw [if_pos z]
      unfold fiber Environment.rightJob
      dsimp only
      have h' : ¬0<(rightSourceBucket (s.1.inp s.2)).varsBlock.set.card := h
      rw [dif_neg h']
      exact (empty_right_bank _ _ _ _ _).symm
  let ell := all.first.second.successor.computes
  have cfg : Computes src (fun s=>(s.1.rightPacket s.2).config) := by
    apply (right_actual_mode_width.both (bank.both (all.first.first.computes.both ell))).congr
    intro s
    let A := s.1.rightJob s.2 (fun _=>false)
    change pair (tally A.g.totalWidth) (pair A.bank (pair (tally s.1.p) (tally (s.1.d+1))))
      = rightConfig A
    unfold rightConfig
    rw [(right_dims s.1 s.2 (fun _=>false)).1,(right_dims s.1 s.2 (fun _=>false)).2]
  have J : Computes src (fun s=>tally (s.1.rightPacket s.2).groups) := by
    apply r.first.second.first.computes.congr
    intro s
    unfold Environment.rightPacket Environment.rightJob
    dsimp only
    by_cases h : 0<(rightSourceBucket (s.1.inp s.2)).varsBlock.set.card
    · rw [dif_pos h]
      exact congrArg tally ((s.1.m.group_count true s.2).symm)
    · rw [dif_neg h]
      exact congrArg tally ((s.1.m.group_count true s.2).symm)
  exact (constant src [true]).computes.both (J.both (right_actual_mode_bank.both cfg))
/-- A constant one-variable zero-incidence example used solely to keep
the branch's raw reader valid. Its output is discarded on empty groups. -/
def fixedRightBucket : NativeBucket.Job := ⟨⟨1,[]⟩,1,0,0,by decide⟩

def fixedRight : RightNonempty := ⟨fixedRightBucket,by decide⟩

theorem actual_right_packet_unadvised :
    Computes (SideSite.source true) (fun s=>(s.1.rightPacket s.2).bytes) :=
  actual_right_packet fixedRight

#print axioms actual_right_packet_unadvised
#print axioms right_fiber_cast
#print axioms right_actual_mode_width
#print axioms right_actual_mode_bank
#print axioms actual_right_packet
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata









set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open NativeDescriptorMonomials (groupRaw NonemptyGroup group_row_count measured_book)

theorem logical_row_cast {n m : Nat} (h : n=m) (a : NativeTestProjection.Item n) :
    let A : NativeTestProjection.Item m := h ▸ a
    pair (List.ofFn A.flags) (NativeTestProjection.Query.mk m (fun _=>false) A).bank =
      pair (List.ofFn a.flags) (NativeTestProjection.Query.mk n (fun _=>false) a).bank := by
  cases h
  rfl

theorem generated_left_rows (a : Environment) (i : Fin a.m.a.J)
    (h : 0<(leftSourceBucket (a.inp i)).rowsBlock.set.card) :
    book (a.leftJob i (fun _=>false)).script.frames =
      book (NonemptyGroup.mk (leftSourceBucket (a.inp i)) h).frames := by
  rw [Environment.leftJob,dif_pos h]
  unfold NativeGroupedTests.Job.script NativeTestBook.Job.frames NonemptyGroup.frames
  congr 1
  apply List.map_congr_left
  intro j _
  congr 1
  exact logical_row_cast _ _

theorem left_actual_mode_width :
    Computes (SideSite.source false)
      (fun s=>tally (s.1.leftJob s.2 (fun _=>false)).g.totalWidth) := by
  let src := SideSite.source false
  let raw := (copy src).second
  have req := (actual_group_requests false).reindex SideSite.group
  have step := (actual_mode_group_width false).reindex SideSite.group
  apply (raw.computes.then_ (req.then_ step)).congr
  intro s
  unfold Environment.leftJob
  dsimp only [SideSite.group, Function.comp_apply]
  by_cases h : 0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    rfl

theorem left_actual_mode_bank :
    Computes (SideSite.source false)
      (fun s=>(s.1.leftJob s.2 (fun _=>false)).g.bank) := by
  let src := SideSite.source false
  let raw := (copy src).second
  apply (raw.computes.then_ ((actual_mode_bank_from_whole false).reindex SideSite.group)).congr
  intro s
  unfold Environment.leftJob
  dsimp only [SideSite.group, Function.comp_apply]
  by_cases h : 0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    rfl

set_option maxHeartbeats 5000000 in
/-- Byte-exact left packet. The only canned input is a fixed single
zero-polynomial row used to keep the positive-case reader legal; its
produced archive is discarded when the actual measured count is zero. -/
theorem actual_left_packet (default : NonemptyGroup) :
    Computes (SideSite.source false) (fun s=>(s.1.leftPacket s.2).bytes) := by
  let src := SideSite.source false
  let all := copy src
  let r := all.second
  let gr := fun s : SideSite=>leftSourceBucket s.group
  have Q : Prints src (groupRaw ∘ gr) :=
    (r.first.second.first.both r.first.first).both r.first.second.second
  have cnt := Q.computes.then_ (group_row_count.reindex gr)
  let stage := fun s : SideSite=>pair (tally (gr s).rowsBlock.set.card) (groupRaw (gr s))
  have base : Computes src stage := cnt.both Q.computes
  let ghost := fun s : SideSite=>
    if h : 0<(gr s).rowsBlock.set.card then (⟨gr s,h⟩ : NonemptyGroup) else default
  let v := copy stage
  have guard : Prints stage (fun s=>groupRaw (ghost s).b) := by
    apply (v.first.ifEmpty (constant stage (groupRaw default.b)) v.second).congr
    intro s
    change (if (tally (gr s).rowsBlock.set.card).length=0
      then groupRaw default.b else groupRaw (gr s)) = groupRaw (ghost s).b
    by_cases h : 0<(gr s).rowsBlock.set.card
    · have nz : (tally (gr s).rowsBlock.set.card).length≠0 := by
        simp [tally,Nat.ne_of_gt h]
      rw [if_neg nz,show ghost s=⟨gr s,h⟩ from dif_pos h]
    · have hz : (tally (gr s).rowsBlock.set.card).length=0 := by
        simp [tally,Nat.eq_zero_of_not_pos h]
      rw [if_pos hz,show ghost s=default from dif_neg h]
  have posBook := base.then_ (guard.computes.then_ (measured_book.reindex ghost))
  have emptyBook := left_actual_mode_width.then_
    (NativeEmptyGroup.prints_static_book.reindex (fun s : SideSite=>
      (s.1.leftJob s.2 (fun _=>false)).g.totalWidth)).computes
  let jb := fun s : SideSite=>s.1.leftJob s.2 (fun _=>false)
  have testBook : Computes src (fun s=>book (jb s).script.frames) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty cnt emptyBook posBook).congr
    intro s
    simp only [Function.comp_apply]
    by_cases h : 0<(gr s).rowsBlock.set.card
    · have hn : (tally (gr s).rowsBlock.set.card).length≠0 := by simpa [tally] using Nat.ne_of_gt h
      rw [if_neg hn]
      rw [show ghost s=⟨gr s,h⟩ from dif_pos h]
      exact (generated_left_rows s.1 s.2 h).symm
    · have hz := Nat.eq_zero_of_not_pos h
      have he : (tally (gr s).rowsBlock.set.card).length=0 := by simp [tally,hz]
      rw [if_pos he]
      unfold jb Environment.leftJob
      try dsimp only
      have h' : ¬0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card := h
      rw [dif_neg h',empty_left_book]
      rfl
  have more : Computes src (fun s=>tally (jb s).more) := by
    apply ((cnt.both (constant src [true]).computes).then_
      (difference (fun s : SideSite=>tally (gr s).rowsBlock.set.card) (fun _=>[true])).computes).congr
    intro s
    simp only [tally,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
    unfold jb Environment.leftJob
    try dsimp only
    by_cases h : 0<(gr s).rowsBlock.set.card
    · have h' : 0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card := h
      rw [dif_pos h']
      rfl
    · have h' : ¬0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card := h
      rw [dif_neg h']
      change tally ((gr s).rowsBlock.set.card-1)=tally 0
      rw [Nat.eq_zero_of_not_pos h]
  have cfg : Computes src (fun s=>(s.1.leftPacket s.2).config) := by
    apply (left_actual_mode_width.both (more.both (testBook.both
      (all.first.first.computes.both (all.first.second.computes.both r.first.second.second.length_.computes))))).congr
    intro s
    let A := jb s
    change pair (tally A.g.totalWidth) (pair (tally A.more) (pair (book A.script.frames)
      (pair (tally s.1.p) (pair (tally s.1.d) (tally s.1.m.a.q.input.length))))) = A.config
    have dd : A.d=s.1.d := Nat.add_right_cancel ((left_dims s.1 s.2 (fun _=>false)).2)
    have hh : A.Y=s.1.m.a.q.input.length := by
      unfold A jb Environment.leftJob
      dsimp only
      split <;> rfl
    unfold NativeGroupedTests.Job.config
    rw [(left_dims s.1 s.2 (fun _=>false)).1,dd,hh]
  have J : Computes src (fun s=>tally (s.1.leftPacket s.2).groups) := by
    apply r.first.second.first.computes.congr
    intro s
    unfold Environment.leftPacket Environment.leftJob
    try dsimp only
    by_cases h : 0<(gr s).rowsBlock.set.card
    · have h' : 0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card := h
      rw [dif_pos h']
      exact congrArg tally (s.1.m.group_count false s.2).symm
    · have h' : ¬0<(leftSourceBucket (s.1.inp s.2)).rowsBlock.set.card := h
      rw [dif_neg h']
      exact congrArg tally (s.1.m.group_count false s.2).symm
  exact (constant src [false]).computes.both (J.both (left_actual_mode_bank.both cfg))

def fixedLeftBucket : NativeBucket.Job := ⟨⟨0,[[]]⟩,1,0,0,by decide⟩
def fixedLeft : NonemptyGroup := ⟨fixedLeftBucket,by decide⟩

theorem actual_left_packet_unadvised :
    Computes (SideSite.source false) (fun s=>(s.1.leftPacket s.2).bytes) :=
  actual_left_packet fixedLeft

#print axioms actual_left_packet_unadvised
#print axioms logical_row_cast
#print axioms generated_left_rows
#print axioms left_actual_mode_width
#print axioms left_actual_mode_bank
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata









set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeVertexIngress (payload)

def routedIndex (a : Environment) (side : Bool) (j : Nat) : Fin a.m.a.J :=
  ⟨min (a.m.a.J-1) (if side then j-a.m.a.J else j), (min_le_left ..).trans_lt (by
    have p := a.m.a.pos
    omega)⟩

def routedSite (side : Bool) (s : VertexSite) : SideSite :=
  ⟨s.1, routedIndex s.1 side s.2⟩

def originalSite := descriptorSite Environment.initial

theorem measure_site_group (side : Bool) :
    Prints originalSite (fun s=>tally (routedIndex s.1 side s.2).val) := by
  let p := copy originalSite
  have j : Prints originalSite (fun s=>tally s.1.m.a.J) :=
    p.first.second.second.first.first
  have cap : Prints originalSite (fun s=>tally (s.1.m.a.J-1)) := by
    apply ((j.both (constant originalSite [true])).then_
      (difference (fun s : VertexSite=>tally s.1.m.a.J) (fun _=>[true]))).congr
    intro s
    simp [tally]
  have raw : Prints originalSite
      (fun s=>tally (if side then s.2-s.1.m.a.J else s.2)) := by
    cases side with
    | false => exact p.second
    | true =>
      apply ((p.second.both j).then_ (difference (fun s : VertexSite=>tally s.2)
        (fun s=>tally s.1.m.a.J))).congr
      intro s
      simp [tally]
  exact ActualPascal.smaller cap raw

theorem prints_side_site (side : Bool) :
    Prints originalSite (SideSite.source side ∘ routedSite side) := by
  let p := copy originalSite
  let raw := p.first.second.second
  have d : Prints originalSite (fun s=>tally s.1.d) := by
    apply ((p.first.first.second.second.second.both (constant originalSite [true])).then_
      (difference (fun s : VertexSite=>tally (s.1.d+1)) (fun _=>[true]))).congr
    intro s
    simp [tally]
  let pre := (p.first.first.second.second.first.both d)
  let code := (measure_site_group side).both raw.first
  apply (pre.both (code.both raw.second)).congr
  intro s
  unfold SideSite.source modeGroupPrep wholeMode RawMenu.Job.src RawMenu.modeJob
  dsimp only [Function.comp_apply,RawMenu.plan,filterPlan]
  rw [List.map_map,List.map_map]
  rfl

theorem one_side_packet (side : Bool) :
    Computes originalSite
      (fun s=>if side then (s.1.rightPacket (routedIndex s.1 true s.2)).bytes
        else (s.1.leftPacket (routedIndex s.1 false s.2)).bytes) := by
  cases side with
  | false => exact (prints_side_site false).computes.then_ (actual_left_packet_unadvised.reindex (routedSite false))
  | true => exact (prints_side_site true).computes.then_ (actual_right_packet_unadvised.reindex (routedSite true))

def paddedOrdinal (s : VertexSite) : Nat := s.2+1

theorem site_tally :
    Prints originalSite (fun s=>tally s.1.m.a.J) :=
  (copy originalSite).first.second.second.first.first

theorem site_capacity :
    Prints originalSite (fun s=>tally (s.1.m.a.J+s.1.m.a.J)) := by
  let n := fun s : VertexSite=>![s.1.m.a.J,s.1.m.a.J]
  have n_ (i : Fin 2) : Prints originalSite (fun s=>tally (n s i)) := by
    fin_cases i <;> exact site_tally
  open WordSimulation.MultiTape CounterCode.Stmt.Emitter in
  exact term originalSite (by decide:2≤252) n n_ ((Term.var 0).plus (Term.var 1))

theorem falls_below (bound : VertexSite → Nat)
    (b : Prints originalSite (tally ∘ bound)) :
    Computes originalSite (fun s=>tally (paddedOrdinal s-bound s)) := by
  let i := (copy originalSite).second.successor
  apply ((i.both b).then_ (difference (tally ∘ paddedOrdinal) (tally ∘ bound))).computes.congr
  intro s
  simp [tally]

theorem true_index_left (a : Environment) (j : Nat) (h : j<a.m.a.J) :
    Fin.castAdd a.m.a.J (routedIndex a false j) =
      (⟨j,by omega⟩ : Fin (a.m.a.J+a.m.a.J)) := by
  apply Fin.ext
  change min (a.m.a.J-1) j = j
  exact min_eq_right (by omega)

theorem true_index_right (a : Environment) (j : Nat) (h : a.m.a.J≤j)
    (w : j<a.m.a.J+a.m.a.J) :
    Fin.natAdd a.m.a.J (routedIndex a true j) =
      (⟨j,w⟩ : Fin (a.m.a.J+a.m.a.J)) := by
  apply Fin.ext
  change a.m.a.J + min (a.m.a.J-1) (j-a.m.a.J) = j
  rw [min_eq_right (by omega)]
  omega

theorem actual_mode_packet :
    Computes originalSite (fun s=>payload s.1.graph s.1.table s.2) := by
  let le := falls_below (fun s=>s.1.m.a.J) site_tally
  let cap := falls_below (fun s=>s.1.m.a.J+s.1.m.a.J) site_capacity
  let pick := SharpUpper.Canonical.Loop.Computes.selectEmpty le
      (one_side_packet false) (one_side_packet true)
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty cap pick
    (constant originalSite []).computes).congr
  intro s
  obtain ⟨a,j⟩ := s
  have one (b : Nat) : (tally (j+1-b)).length=0 ↔ j<b := by
    simp only [tally,List.length_replicate]
    omega
  change (if (tally (j+1-(a.m.a.J+a.m.a.J))).length=0 then
      (if (tally (j+1-a.m.a.J)).length=0 then
        (a.leftPacket (routedIndex a false j)).bytes else
        (a.rightPacket (routedIndex a true j)).bytes) else []) =
      payload a.graph a.table j
  unfold payload
  change _=(if w : j<a.m.a.J+a.m.a.J then (a.table ⟨j,w⟩).bytes else [])
  by_cases h : j<a.m.a.J+a.m.a.J
  · rw [if_pos ((one _).mpr h),dif_pos h]
    by_cases l : j<a.m.a.J
    · rw [if_pos ((one _).mpr l),←true_index_left a j l,Environment.table,Fin.addCases_left]
    · rw [if_neg (fun z=>l ((one _).mp z)),←true_index_right a j (Nat.le_of_not_gt l) h,
        Environment.table,Fin.addCases_right]
  · rw [if_neg (fun z=>h ((one _).mp z)),dif_neg h]

#print axioms actual_mode_packet
#print axioms measure_site_group
#print axioms prints_side_site
#print axioms one_side_packet
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeVertexIngress (payload)

def Environment.measuredBase (a : Environment) :=
  pair (pair (tally (a.graph.V+a.graph.H)) (tally a.graph.width)) a.initial

/-- Actual all-vertex archive without any packet, width or index advice
in the source encoding. Ordinary polynomial-time and all-prefix space
are for the same emitted raw descriptor. -/
theorem actual_complete_descriptor :
    Computes Environment.initial Environment.descriptor := by
  let src := Environment.measuredBase
  let copy_ := copy src
  have cap : Prints src (fun a=>tally (a.graph.V+a.graph.H)) := copy_.first.first
  have width : Prints src (fun a=>tally a.graph.width) := copy_.first.second
  have p (a : Environment) : 0<a.graph.V+a.graph.H := by
    change 0<a.m.a.J+a.m.a.J
    exact Nat.add_pos_left a.m.a.pos _
  let sg := descriptorSite src
  let v := copy sg
  have sites : Prints sg originalSite := v.first.second.both v.second
  have book := actual_descriptor_gather src width cap p
    (sites.computes.then_ actual_mode_packet)
  exact ((measured_exact_dimensions.both (copy Environment.initial).computes).then_ book)

theorem actual_root_frame :
    Computes Environment.initial (OriginalGraph.source ∘ Environment.graph) :=
  emits_measured_native_root actual_complete_descriptor

#print axioms actual_complete_descriptor
#print axioms actual_root_frame
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem actual_bare_frame (c : Nat) :
    Computes (fun a : ActiveMode c=>a.a.initial) (fun a=>a.raw.source) := by
  exact (actual_root_frame.reindex (fun a : ActiveMode c=>a.a)).then_
    (actual_bare_projection c).computes
/-- One physical mode through measured descriptor construction and the
same actual D1 local callback. Scope is the literal network contraction,
not yet the sum over all modes nor the parity predicate count. -/
theorem measured_one_mode (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d : Nat,
      ∀ (a : ActiveMode c) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.a.graph.E+a.a.graph.ell+declarationSize a.a.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.a.graph+1)^b
      let G := C*(a.a.initial.length+1)^d
      ∃ t : Nat,
        (t : ℝ) ≤ G+1+(P : ℝ)*(((2^(L*k)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.a.graph.E (maximum a.a.graph)) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.a.initial)
          (Fields.word (words a.a.graph.p a.a.graph.ell
            (finiteReads a.a.graph.p a.a.graph.ell a.raw.job.original))) t
          (max G (P+4096*U)) := by
  obtain ⟨D,i,C,d,pre⟩ := actual_bare_frame c
  obtain ⟨V,o,A,e,K,B,b,run⟩ := NativeVertexCall.measured_d1 c
  refine ⟨call D i V,Preparation.slot i o,A,e,K,B,b,C,d,?_⟩
  intro a k L h
  dsimp only
  obtain ⟨t,ht,tape⟩ := pre a
  obtain ⟨v,hv,res⟩ := run a.raw a.a.localEval (L*k) (layout_with_syntax a.a k L h)
    rfl (Nat.succ_pos a.a.d) a.cap
  obtain ⟨w,hw,whole⟩ := NativeDfsControl.FileCall.executed D i V o _ _ _ _ _ _ _ tape res
  refine ⟨w,?_,whole⟩
  have hh : (w:ℝ)≤t+1+v := by exact_mod_cast hw
  exact hh.trans (add_le_add (add_le_add_right (by exact_mod_cast ht) 1) hv)

#print axioms measured_one_mode
#print axioms actual_bare_frame
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


