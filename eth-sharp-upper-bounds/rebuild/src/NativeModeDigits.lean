import NativeModeFoundation
import Paper7.NativeDfsLeafMaskFile
import NativeWordPrefix
import TrackGather
import NativeBucketMenu

set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (choose takeBit)

structure DigitStep where
  K : Nat
  bit : Bool
  tail : List Bool
  acc : Nat
  power : Nat

def DigitStep.source (s : DigitStep) :=
  false::pair (tally s.K) (pair (s.bit::s.tail) (pair (tally s.acc) (tally s.power)))

def DigitStep.next (s : DigitStep) :=
  s.tail.isEmpty::pair (tally s.K) (pair s.tail
    (pair (tally (s.acc+(if s.bit then s.power else 0))) (tally (s.power+s.power))))

/-- Ordinary one-bit little-endian decoding. The virtual coefficient's
value is permitted to grow only in the separately bounded digit context;
this is not a unary expansion of the entire global mode counter. -/
theorem digit_step : Prints DigitStep.source DigitStep.next := by
  let pop : Prints DigitStep.source (fun s=>pair (tally s.K)
      (pair (s.bit::s.tail) (pair (tally s.acc) (tally s.power)))) :=
    dropOne (fun _=>false) _
  let raw := pop.second
  let t : Prints DigitStep.source DigitStep.tail :=
    raw.first.then_ (dropOne DigitStep.bit DigitStep.tail)
  have head_ : Prints DigitStep.source (fun s=>[s.bit]) :=
    raw.first.then_ (takeBit DigitStep.bit DigitStep.tail)
  have tag : Prints DigitStep.source (fun s=>[s.tail.isEmpty]) := by
    apply (t.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro s
    cases s.tail <;> simp
  let step := raw.second.first
  let p := raw.second.second
  have b : Prints DigitStep.source (fun s=>tally (s.acc+(if s.bit then s.power else 0))) := by
    apply (choose head_ (step.append p) step).congr
    intro s
    cases s.bit <;> simp [tally]
  have m : Prints DigitStep.source (fun s=>tally (s.power+s.power)) := by
    apply (p.append p).congr
    intro s
    simp [tally]
  exact tag.append (pop.first.both (t.both (b.both m)))

#print axioms digit_step
end SharpETH.Compact.ModeTraversal




set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical.Loop

theorem digit_power_size (K : Nat) : 2^(Nat.clog 2 (K+1))≤2*(K+1) := by
  cases K with
  | zero => rw [Nat.zero_add,Nat.clog_one_right,pow_zero]; decide
  | succ k =>
    have c := Nat.pow_pred_clog_lt_self (b:=2) (by decide)
      (by omega : 1<k+1+1)
    cases e : Nat.clog 2 (k+1+1) with
    | zero => rw [pow_zero]; omega
    | succ w =>
      rw [e] at c
      simp only [Nat.pred_succ] at c
      rw [pow_succ]
      omega

theorem lowNum_append_eq (x y : List Bool) :
    lowNum (x++y) = lowNum x+2^x.length*lowNum y := by
  induction x with
  | nil => simp [lowNum]
  | cons b bs ih =>
    simp only [List.cons_append,lowNum,List.length_cons,pow_succ,ih]
    ring

structure DigitInput where
  K : Nat
  bits : List Bool
  size : bits.length=Nat.clog 2 (K+1)

def DigitInput.file (a : DigitInput) := pair (tally a.K) a.bits
def DigitInput.full (a : DigitInput) := a.bits++[false]

def DigitInput.stage (a : DigitInput) (j : Nat) :=
  pair (tally a.K) (pair (a.full.drop j)
    (pair (tally (lowNum (a.full.take j))) (tally (2^j))))

theorem digit_state_poly (a : DigitInput) (j : Nat) (h : j≤a.full.length) :
    (a.stage j).length ≤ 20*((a.stage 0).length+1) := by
  have H : 2^j≤4*(a.K+1) := by
    have E : a.full.length = Nat.clog 2 (a.K+1)+1 := by
      rw [DigitInput.full,List.length_append,a.size]
      rfl
    have N := (Nat.pow_le_pow_right (show 0<2 by decide) h).trans
      (show 2^a.full.length≤4*(a.K+1) by
        rw [E,pow_succ]
        have B := digit_power_size a.K
        omega)
    exact N
  have M : lowNum (a.full.take j)≤4*(a.K+1) := by
    have b := lowNum_range (a.full.take j)
    rw [List.length_take,min_eq_left h] at b
    exact b.le.trans H
  have tails : (a.full.drop j).length≤a.full.length := by rw [List.length_drop]; exact Nat.sub_le _ _
  simp only [DigitInput.stage,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
    List.drop_zero,List.take_zero,pow_zero,lowNum] at *
  omega

#print axioms digit_power_size
#print axioms lowNum_append_eq
#print axioms digit_state_poly
end SharpETH.Compact.ModeTraversal


set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical.Loop

abbrev Position := Σ a : DigitInput, Fin a.full.length

def atBit (p : Position) : Bool := p.1.full.get p.2

def atStep (p : Position) : DigitStep :=
  ⟨p.1.K,atBit p,p.1.full.drop (p.2.val+1),lowNum (p.1.full.take p.2.val),2^p.2.val⟩

theorem digit_entry_bytes (p : Position) :
    (atStep p).source = false::p.1.stage p.2.val := by
  unfold atStep DigitStep.source DigitInput.stage
  dsimp only
  rw [List.drop_eq_getElem_cons p.2.isLt]
  rfl

theorem digit_next_bytes (p : Position) :
    (atStep p).next = decide (p.2.val+1=p.1.full.length)::p.1.stage (p.2.val+1) := by
  unfold atStep DigitStep.next DigitInput.stage
  dsimp only
  have stop : (p.1.full.drop (p.2.val+1)).isEmpty=decide (p.2.val+1=p.1.full.length) := by
    apply Bool.eq_iff_iff.mpr
    have H := p.2.isLt
    simp only [List.isEmpty_iff_length_eq_zero,List.length_drop,decide_eq_true_eq]
    omega
  have num : lowNum (p.1.full.take (p.2.val+1)) =
      lowNum (p.1.full.take p.2.val)+(if atBit p then 2^p.2.val else 0) := by
    rw [List.take_succ_eq_append_getElem p.2.isLt,lowNum_append_eq,
      List.length_take,min_eq_left p.2.isLt.le]
    rw [show p.1.full[p.2.val]=atBit p from rfl]
    cases atBit p <;> simp [lowNum]
  rw [stop,num,pow_succ,Nat.mul_two]

theorem actual_digit_step :
    Computes (fun p : Position=>false::p.1.stage p.2.val)
      (fun p=>decide (p.2.val+1=p.1.full.length)::p.1.stage (p.2.val+1)) := by
  have rd := digit_step.computes.reindex atStep
  rw [show DigitStep.source ∘ atStep=(fun p : Position=>false::p.1.stage p.2.val) from funext digit_entry_bytes,
    show DigitStep.next ∘ atStep=(fun p : Position=>decide (p.2.val+1=p.1.full.length)::p.1.stage (p.2.val+1))
      from funext digit_next_bytes] at rd
  exact rd

set_option maxHeartbeats 1600000 in
theorem actual_digit_decode :
    Computes DigitInput.file (fun a=>tally (lowNum a.bits)) := by
  have pos (a : DigitInput) : 0<a.full.length := by simp [DigitInput.full]
  have c (a : DigitInput) : a.full.length≤20*((a.stage 0).length+1)^1 := by
    simp only [DigitInput.stage,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
      List.drop_zero,List.take_zero,pow_zero,lowNum,pow_one]
    omega
  have b (a : DigitInput) (j : Nat) (hj : j≤a.full.length) :
      (a.stage j).length≤20*((a.stage 0).length+1)^1 := by
    simpa using digit_state_poly a j hj
  have loop := computes_trajectory (fun a=>a.full.length) DigitInput.stage pos c b actual_digit_step
  let raw := copy DigitInput.file
  have first : Prints DigitInput.file (fun a=>a.stage 0) :=
    raw.first.both ((raw.second.append (constant DigitInput.file [false])).both
      ((constant DigitInput.file []).both (constant DigitInput.file [true])))
  let out := copy (fun a : DigitInput=>a.stage a.full.length)
  have last : Prints (fun a : DigitInput=>a.stage a.full.length) (fun a=>tally (lowNum a.bits)) := by
    apply out.second.second.first.congr
    intro a
    rw [List.take_length,DigitInput.full,lowNum_append_eq]
    simp [lowNum]
  exact (first.computes.then_ loop).then_ last.computes

#print axioms digit_entry_bytes
#print axioms digit_next_bytes
#print axioms actual_digit_step
#print axioms actual_digit_decode
end SharpETH.Compact.ModeTraversal



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def suffixInput (a : NativeWordPrefix.Input) := pair (tally a.length) a.bits

theorem exact_suffix : Prints (fun a : NativeWordPrefix.Measured=>a.a.src)
    (fun a=>a.a.bits.drop a.a.length) := by
  let act := ((second source).drop index).copy_
  apply primitive _ _ (tagged source act)
  intro a
  let data := a.a.src
  let n := data.length
  have sep := pair_within (original data) (n+1) (n+1)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) act
  apply sep.1.trans
  let v := extend (fun _ : Fin 1=>n) (tally a.a.length).length
  have hit : index.eval v=(a.a.bits.take a.a.length).length := by
    rw [index_value,List.length_take,tally,List.length_replicate,min_eq_left a.bound]
  have input : Has (second source) v (memory data) n
      (a.a.bits.take a.a.length++a.a.bits.drop a.a.length) := by
    rw [List.take_append_drop]
    exact sep.2.2
  have H := (input.split index hit).2.raise (Nat.le_succ _)
  apply H.copied
  have room := H.room
  omega

theorem measured_suffix : Prints suffixInput (fun a=>a.bits.drop a.length) := by
  let raw := copy suffixInput
  let cut := fun a : NativeWordPrefix.Input=>min a.bits.length a.length
  have read_ : Prints suffixInput (fun a=>tally (cut a)) :=
    ActualPascal.smaller raw.second.length_ raw.first
  let target := fun a : NativeWordPrefix.Input=>
    NativeWordPrefix.Measured.mk ⟨cut a,a.bits⟩ (min_le_left ..)
  apply ((read_.both raw.second).then_ (exact_suffix.reindex target)).congr
  intro a
  change a.bits.drop (min a.bits.length a.length) = a.bits.drop a.length
  by_cases h : a.length≤a.bits.length
  · rw [min_eq_right h]
  · have hn : a.bits.length≤a.length := Nat.le_of_not_ge h
    rw [min_eq_left hn,List.drop_length,List.drop_eq_nil_of_le hn]

structure Slice where
  offset : Nat
  len : Nat
  word : List Bool

def Slice.input (a : Slice) := pair (tally a.offset) (pair (tally a.len) a.word)

def Slice.output (a : Slice) := (a.word.drop a.offset).take a.len

theorem actual_slice : Prints Slice.input Slice.output := by
  let p := copy Slice.input
  let prep := p.first.both p.second.second
  let rest := fun a : Slice=>NativeWordPrefix.Input.mk a.offset a.word
  have b := prep.then_ (measured_suffix.reindex rest)
  exact (p.second.first.both b).then_
    (NativeWordPrefix.print_prefix.reindex (fun a : Slice=>⟨a.len,a.word.drop a.offset⟩))

#print axioms exact_suffix
#print axioms measured_suffix
#print axioms actual_slice
end SharpETH.Compact.ModeTraversal


set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure ModeBuffer where
  K : Nat
  J : Nat
  bits : List Bool
  fit : bits.length=(Nat.clog 2 (K+1))*(J*J)

def ModeBuffer.width (a : ModeBuffer) := Nat.clog 2 (a.K+1)
def ModeBuffer.source (a : ModeBuffer) :=
  pair (tally a.K) (pair (tally a.width) (pair (tally a.J) a.bits))

structure DegreeSlot where
  m : ModeBuffer
  g : Fin m.J
  h : Fin m.J

def DegreeSlot.source (a : DegreeSlot) :=
  pair a.m.source (pair (tally a.g.val) (tally a.h.val))

def DegreeSlot.start (a : DegreeSlot) := a.m.width*(a.g.val*a.m.J+a.h.val)

def DegreeSlot.slice (a : DegreeSlot) : Slice := ⟨a.start,a.m.width,a.m.bits⟩

theorem slice_fits (a : DegreeSlot) : a.start+a.m.width≤a.m.bits.length := by
  have gd : a.g.val+1≤a.m.J := a.g.isLt
  have hd : a.h.val+1≤a.m.J := a.h.isLt
  have y : (a.g.val+1)*a.m.J ≤ a.m.J*a.m.J := Nat.mul_le_mul_right _ gd
  rw [Nat.add_mul,Nat.one_mul] at y
  have r : a.g.val*a.m.J+a.h.val+1≤a.m.J*a.m.J := by omega
  rw [DegreeSlot.start,←Nat.mul_succ,a.m.fit]
  exact Nat.mul_le_mul_left _ r

def DegreeSlot.digit (a : DegreeSlot) : DigitInput :=
  ⟨a.m.K,a.slice.output,by
    have h := slice_fits a
    change ((a.m.bits.drop a.start).take a.m.width).length=a.m.width
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]⟩

theorem actual_slot_offset :
    Prints DegreeSlot.source (fun a=>tally a.start) := by
  let s := DegreeSlot.source
  let p := copy s
  let values := fun a : DegreeSlot=>![a.m.width,a.g.val,a.m.J,a.h.val]
  have reads (i : Fin 4) : Prints s (fun a=>tally (values a i)) := by
    fin_cases i
    · exact p.first.second.first
    · exact p.second.first
    · exact p.first.second.second.first
    · exact p.second.second
  let Q := (Term.var 0 : Term 4).times
    (((Term.var 1).times (.var 2)).plus (.var 3))
  apply (term s (by decide:4≤252) values reads Q).congr
  intro a
  apply congrArg tally
  simp [Q,Term.times_value,Term.plus,Term.eval,Bin.eval,values,DegreeSlot.start]

theorem actual_degree_digit :
    Computes DegreeSlot.source (fun a=>tally (lowNum a.digit.bits)) := by
  let p := copy DegreeSlot.source
  have δ := (actual_slot_offset.both (p.first.second.first.both p.first.second.second.second)).then_
    (actual_slice.reindex DegreeSlot.slice)
  exact (p.first.first.both δ).computes.then_ (actual_digit_decode.reindex DegreeSlot.digit)

theorem rendered_degree_record :
    Computes DegreeSlot.source (fun a=>pair (tally a.g.val)
      (pair (tally a.h.val) (tally (lowNum a.digit.bits)))) := by
  let p := copy DegreeSlot.source
  exact p.second.first.computes.both (p.second.second.computes.both actual_degree_digit)

#print axioms slice_fits
#print axioms actual_slot_offset
#print axioms actual_degree_digit
#print axioms rendered_degree_record
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open SharpETH.Compact.ActualTrack (gather gathered)
open NativeBucket.Width.Menu (Request)
open SharpUpper.Canonical (serial)

abbrev PositiveBuffer := {m : ModeBuffer // 0<m.J}
abbrev OuterSite := PositiveBuffer × Nat
abbrev InnerSite := OuterSite × Nat

def clippedOrdinal (b : PositiveBuffer) (u : Nat) : Fin b.val.J :=
  ⟨min (b.val.J-1) u,(min_le_left ..).trans_lt (by have p := b.property; omega)⟩

def outerInput (s : OuterSite) := pair s.1.val.source (tally s.2)
def innerInput (s : InnerSite) := pair (outerInput s.1) (tally s.2)

def innerDegree (s : InnerSite) : DegreeSlot :=
  ⟨s.1.1.val,clippedOrdinal s.1.1 s.1.2,clippedOrdinal s.1.1 s.2⟩

def degreeRequest (a : DegreeSlot) : Request :=
  ⟨a.g.val,a.h.val,lowNum a.digit.bits⟩

def innerOutput (s : InnerSite) :=
  pair (degreeRequest (innerDegree s)).file []

theorem clipped_exact (b : PositiveBuffer) (i : Fin b.val.J) :
    clippedOrdinal b i.val=i := by
  apply Fin.ext
  exact min_eq_right (by have m := i.isLt; have p := b.property; omega)

theorem emits_one_mode_record :
    Computes innerInput innerOutput := by
  let src := copy innerInput
  have n : Prints innerInput (fun s=>tally s.1.1.val.J) :=
    src.first.first.second.second.first
  have limit : Prints innerInput (fun s : InnerSite=>tally (s.1.1.val.J-1)) := by
    apply ((n.both (constant innerInput [true])).then_
      (difference (fun s : InnerSite=>tally s.1.1.val.J) (fun _=>[true]))).congr
    intro s
    simp [tally]
  let g := ActualPascal.smaller limit src.first.second
  let h := ActualPascal.smaller limit src.second
  have prep : Prints innerInput (DegreeSlot.source ∘ innerDegree) :=
    src.first.first.both (g.both h)
  exact (prep.computes.then_ (rendered_degree_record.reindex innerDegree)).both
    (constant innerInput []).computes

def perRow (a : PositiveBuffer) (g : Fin a.val.J) :=
  (List.finRange a.val.J).map (fun h=>degreeRequest ⟨a.val,g,h⟩)

def allRequests (a : PositiveBuffer) :=
  (List.finRange a.val.J).flatMap (perRow a)

private theorem serial_as_frames (xs : List (List Bool)) :
    serial xs = xs.flatMap (fun x=>pair x []) := by
  rfl

theorem emits_one_row :
    Computes outerInput (fun s=>serial ((perRow s.1 (clippedOrdinal s.1 s.2)).map Request.file)) := by
  let n := fun s : OuterSite=>s.1.val.J-1
  let p := copy outerInput
  have K : Prints outerInput (fun s=>tally s.1.val.J) := p.first.second.second.first
  have less : Prints outerInput (tally ∘ n) := by
    apply ((K.both (constant outerInput [true])).then_
      (difference (fun s : OuterSite=>tally s.1.val.J) (fun _=>[true]))).congr
    intro s
    simp [tally,n]
  let matrix := gather outerInput n (fun s i=>innerOutput (s,i)) emits_one_mode_record
  apply ((less.both p).computes.then_ matrix).congr
  intro s
  unfold gathered n
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr s.1.property)]
  rw [←List.map_coe_finRange,List.flatMap_map,serial_as_frames]
  unfold perRow
  simp only [List.map_map,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  unfold innerOutput innerDegree
  simp only [clipped_exact,Function.comp_apply]

theorem actual_row_major_requests :
    Computes (fun a : PositiveBuffer=>a.val.source)
      (fun a=>serial ((allRequests a).map Request.file)) := by
  let f := fun a : PositiveBuffer=>a.val.source
  let p := copy f
  let n := fun a : PositiveBuffer=>a.val.J-1
  have K : Prints f (fun a=>tally a.val.J) := p.second.second.first
  have u : Prints f (tally ∘ n) := by
    apply ((K.both (constant f [true])).then_
      (difference (fun a : PositiveBuffer=>tally a.val.J) (fun _=>[true]))).congr
    intro a
    simp [tally,n]
  let out := fun a j=>serial ((perRow a (clippedOrdinal a j)).map Request.file)
  let m := gather f n out emits_one_row
  apply ((u.both p).computes.then_ m).congr
  intro a
  unfold gathered n
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr a.property),←List.map_coe_finRange,List.flatMap_map]
  unfold allRequests
  rw [List.map_flatMap,serial_as_frames,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  unfold out
  rw [clipped_exact,serial_as_frames]

#print axioms emits_one_mode_record
#print axioms emits_one_row
#print axioms actual_row_major_requests
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical.Loop
open NativeBucket.Width.Menu (Base Request selection)
open NativeBucket.Width.RawMenu (Plan collect frame)
open scoped BigOperators

abbrev rejected (b : Base) (r : Request) := (selection b r).b.Ngh < r.d

def checkPlan : Plan Base where
  Elem _ := Request
  base := Base.file
  field _ r := r.file
  default _ := ⟨0,0,0⟩
  out b r := if rejected b r then [true] else []

theorem physically_measured_rejection :
    Computes checkPlan.raw (fun z : Σ b : Base,checkPlan.Elem b=>checkPlan.out z.1 z.2) := by
  let s := checkPlan.raw
  let p := copy s
  let t := fun z : Σ b : Base,checkPlan.Elem b=>(selection z.1 z.2).b
  have A : Prints s (NativeBucket.Job.raw ∘ t) :=
    (p.first.first.both (p.second.first.both p.second.second.first)).both p.first.second
  have count := (A.computes.then_ (NativeBucket.actual_bucket.reindex t)).first
  let fix_ := fun z : Σ b : Base,checkPlan.Elem b=>tally (t z).Ngh
  have B : Computes s fix_ := count
  let d := p.second.second.second
  let after_ := difference (fun z : Σ b : Base,checkPlan.Elem b=>tally z.2.d) fix_
  have le := (d.computes.both B).then_ after_.computes
  have output := Computes.selectEmpty le (constant s []).computes (constant s [true]).computes
  apply output.congr
  intro z
  change (if (tally ((tally z.2.d).length-(tally (t z).Ngh).length)).length=0 then [] else [true]) =
    checkPlan.out z.1 z.2
  simp only [tally,List.length_replicate,Nat.sub_eq_zero_iff_le,checkPlan]
  by_cases h : z.2.d≤(t z).Ngh
  · have hn : ¬rejected z.1 z.2 := Nat.not_lt_of_ge h
    simp only [h,hn,if_true,if_false]
  · have hn : rejected z.1 z.2 := Nat.lt_of_not_ge h
    simp only [h,hn,if_true,if_false]

def digitSumPlan : Plan Base where
  Elem _ := Request
  base := Base.file
  field _ r := r.file
  default _ := ⟨0,0,0⟩
  out _ r := tally r.d

theorem measured_sum_row :
    Computes digitSumPlan.raw (fun z : Σ b : Base,digitSumPlan.Elem b=>digitSumPlan.out z.1 z.2) :=
  (copy digitSumPlan.raw).second.second.second.computes

abbrev RequestList := NativeBucket.Width.RawMenu.Job checkPlan

theorem sum_frames (rs : List Request) :
    rs.flatMap (fun r=>tally r.d)=tally (rs.map Request.d).sum := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,ih]
    exact List.replicate_append_replicate

theorem no_rejected (b : Base) (rs : List Request) :
    (rs.flatMap (checkPlan.out b)).length=0 ↔ ∀ r∈rs, ¬rejected b r := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_eq_zero_iff,ih]
    by_cases e : rejected b r
    · simp [checkPlan,e]
    · simp only [checkPlan,if_neg e,List.length_nil,true_and]
      constructor
      · intro h u hu
        rcases List.mem_cons.mp hu with he|he
        · subst u
          exact e
        · exact h u he
      · intro h u hu
        exact h u (List.mem_cons_of_mem r hu)

theorem actual_mode_digit_sum :
    Computes (fun r : RequestList=>r.src) (fun r=>tally (r.requests.map Request.d).sum) := by
  let D := fun r : RequestList=>(⟨r.a,r.requests⟩ : NativeBucket.Width.RawMenu.Job digitSumPlan)
  apply ((collect digitSumPlan (constant _ ((⟨0,0,0⟩ : Request).file)) measured_sum_row).reindex D).congr
  intro r
  exact sum_frames r.requests

structure GuardInput where
  K : Nat
  req : RequestList

def GuardInput.file (r : GuardInput) := pair (tally r.K) r.req.src

/-- Reject all invalid per-bucket degrees and over-budget vectors before
the arithmetic backend receives an active compact mode. A single
machine reads K and all real degrees from the measured input. The
per-mode table is polynomial-size, never an all-mode bank. -/
theorem actual_guard :
    Computes GuardInput.file
      (fun r=>[decide ((∀ d∈r.req.requests, ¬rejected r.req.a d) ∧ (r.req.requests.map Request.d).sum≤r.K)]) := by
  let s := GuardInput.file
  let i := copy s
  have bad := i.second.computes.then_ ((collect checkPlan (constant _ ((⟨0,0,0⟩ : Request).file))
    physically_measured_rejection).reindex GuardInput.req)
  let val := fun r : GuardInput=>tally (r.req.requests.map Request.d).sum
  have G : Computes s val := i.second.computes.then_ (actual_mode_digit_sum.reindex GuardInput.req)
  have rem := (G.both i.first.computes).then_ (difference val (tally ∘ GuardInput.K)).computes
  have test := bad.append rem
  apply (Computes.selectEmpty test (constant s [true]).computes
    (constant s [false]).computes).congr
  intro r
  change (if ((r.req.requests.flatMap (checkPlan.out r.req.a))++tally ((tally (r.req.requests.map Request.d).sum).length-(tally r.K).length)).length=0
    then [true] else [false]) = _
  have equivalence :
      ((r.req.requests.flatMap (checkPlan.out r.req.a))++
        tally ((tally (r.req.requests.map Request.d).sum).length-(tally r.K).length)).length=0 ↔
        (∀ d∈r.req.requests, ¬rejected r.req.a d) ∧ (r.req.requests.map Request.d).sum≤r.K := by
    simp only [List.length_append,Nat.add_eq_zero_iff,no_rejected,tally,
      List.length_replicate,Nat.sub_eq_zero_iff_le]
    rfl
  by_cases h : (∀ d∈r.req.requests, ¬rejected r.req.a d) ∧ (r.req.requests.map Request.d).sum≤r.K
  · simp only [if_pos (equivalence.mpr h),decide_eq_true h]
  · simp only [if_neg (fun q=>h (equivalence.mp q)),decide_eq_false h]
#print axioms physically_measured_rejection
#print axioms actual_mode_digit_sum
#print axioms actual_guard
end SharpETH.Compact.ModeTraversal


