import NativeBalancedPartition
import NativeIncidenceRowCount

/-! All rows are scanned in original order. This module deliberately
retains a possibly all-zero mask per original test row; all endpoints
derive incidence IDs by filtering this one common row-major stream. -/
namespace SharpETH.Compact.NativeBucket
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records)
open NativeIncidenceEnvelope (Query rowFrames)
open NativeBalancedBlock (Block Site)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Job where
  q : Query
  J : Nat
  g : Nat
  h : Nat
  pos : 0<J

def Job.raw (a : Job) := pair (pair (tally a.J) (pair (tally a.g) (tally a.h))) a.q.input
def Job.rowsBlock (a : Job) : Block := ⟨a.q.rows.length,a.J,a.g,a.pos⟩
def Job.varsBlock (a : Job) : Block := ⟨a.q.n,a.J,a.h,a.pos⟩
def Job.flags (a : Job) := mask a.rowsBlock.set

def cell (b : Block) (x : Bool) (ts : List (Finset (Fin b.n))) : Finset (Fin b.n) :=
  if x then (Site.mk b ts).selected else ∅

def Job.cells (a : Job) :=
  List.zipWith (cell a.varsBlock) a.flags a.q.rows

def Job.Ngh (a : Job) := (a.cells.map Finset.card).sum
def Job.out (a : Job) := pair (tally a.Ngh) (records a.cells)

structure Tick where
  b : Block
  flags : List Bool
  rows : List (List (Finset (Fin b.n)))
  total : Nat
  acc : List Bool

def Tick.file (s : Tick) :=
  pair s.b.src (pair (pair s.flags (rowFrames s.rows)) (pair (tally s.total) s.acc))

def Tick.row (s : Tick) := s.rows.headD []
def Tick.val (s : Tick) := cell s.b (s.flags.headD false) s.row
def Tick.next (s : Tick) : Tick :=
  if s.rows.isEmpty then s else
    ⟨s.b,s.flags.tail,s.rows.tail,s.total+s.val.card,s.acc++records [s.val]⟩

private theorem len (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

private theorem row_cons {n : Nat} (r : List (Finset (Fin n))) (rs : List (List (Finset (Fin n)))) :
    rowFrames (r::rs)=pair (records r) (rowFrames rs) := by
  simp [rowFrames,serial,NativeSupportNormalize.pair_cat]

private theorem row_empty {n : Nat} (rs : List (List (Finset (Fin n)))) :
    (rowFrames rs).length=0 ↔ rs=[] := by
  cases rs with
  | nil => simp [rowFrames,serial]
  | cons r rs => simp [row_cons,len]

theorem physical_step : Computes (fun s : Tick => false::s.file)
    (fun s=>s.rows.isEmpty::s.next.file) := by
  let src := fun s : Tick=>false::s.file
  have raw : Prints src Tick.file := dropOne (fun _=>false) Tick.file
  let dims := raw.first
  let flags := raw.second.first.first
  let rows := raw.second.first.second
  let total := raw.second.second.first
  let acc := raw.second.second.second
  have on_ : Prints src (fun s=>[s.flags.headD false]) := by
    have pad : Prints src (fun s=>s.flags.headD false::s.flags.tail) := by
      apply (flags.ifEmpty (constant src [false]) flags).congr
      intro s;cases s.flags <;> rfl
    exact pad.then_ (Paper7.NativeDfsLeaf.MaskFile.takeBit (fun s : Tick=>s.flags.headD false) (fun s=>s.flags.tail))
  have flags' : Prints src (fun s=>s.flags.tail) := by
    have pad : Prints src (fun s=>s.flags.headD false::s.flags.tail) := by
      apply (flags.ifEmpty (constant src [false]) flags).congr
      intro s;cases s.flags <;> rfl
    exact pad.then_ (dropOne (fun s : Tick=>s.flags.headD false) (fun s=>s.flags.tail))
  have split_ : Prints src (fun s=>pair (records s.row) (rowFrames s.rows.tail)) := by
    apply (rows.ifEmpty (constant src (pair [] [])) rows).congr
    intro s
    cases h:s.rows with
    | nil => simp [Tick.row,h,rowFrames,records,serial]
    | cons r rs =>
      have ne : (rowFrames (r::rs)).length≠0 := fun v=>List.cons_ne_nil _ _ ((row_empty _).mp v)
      change (if (rowFrames (r::rs)).length=0 then _ else rowFrames (r::rs))=_
      rw [if_neg ne]
      simp [h,Tick.row,row_cons]
  let target := fun s : Tick=>Site.mk s.b s.row
  have local_ := (dims.both split_.first).computes.then_
    (NativeBalancedBlock.computes_row_group_count.reindex target)
  have blank : Prints src (fun s=>mask (∅ : Finset (Fin s.b.n))) := by
    apply (dims.first.then_ (substitute (fun s : Tick=>tally s.b.n) (fun _=>[false]))).congr
    intro s
    simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap,tally]
  have prep : Computes src (fun s=>pair [s.flags.headD false]
      (pair (pair (tally (target s).selected.card) (mask (target s).selected)) (pair [] (mask (∅ : Finset (Fin s.b.n)))))) :=
    on_.computes.both (local_.both ((constant src []).both blank).computes)
  let p := copy (fun s=>pair [s.flags.headD false]
      (pair (pair (tally (target s).selected.card) (mask (target s).selected)) (pair [] (mask (∅ : Finset (Fin s.b.n))))))
  have chosen : Computes src (fun s=>pair (tally s.val.card) (mask s.val)) := by
    apply (prep.then_ (Paper7.NativeDfsLeaf.MaskFile.choose p.first p.second.first p.second.second).computes).congr
    intro s
    by_cases h : s.flags.headD false=true
    · have v : s.val=(target s).selected := if_pos h
      rw [if_pos h,v]
    · have v : s.val=(∅ : Finset (Fin s.b.n)) := if_neg h
      rw [if_neg h,v]
      rfl
  let z := fun s : Tick=>pair (pair (tally s.val.card) (mask s.val)) (pair (tally s.total) s.acc)
  have stage : Computes src z := chosen.both (total.both acc).computes
  let q := copy z
  have inc := q.second.first.append q.first.first
  have stamp := q.first.second.both (constant z [])
  have ret : Computes src (fun s=>pair (tally (s.total+s.val.card)) (s.acc++records [s.val])) := by
    apply (stage.then_ (inc.both (q.second.second.append stamp)).computes).congr
    intro s
    rw [NativeSupportNormalize.records_cons]
    simp only [tally,List.replicate_append_replicate]
    rfl
  have stop : Prints src (fun s=>[s.rows.isEmpty]) := by
    apply (rows.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (rowFrames s.rows).length=0 then [true] else [false])=[s.rows.isEmpty]
    simp only [row_empty]
    cases s.rows <;> rfl
  let live := dims.computes.both ((flags'.both split_.second).computes.both ret)
  apply (stop.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty rows.computes raw.computes live)).congr
  intro s
  cases h:s.rows with
  | nil => rw [if_pos ((row_empty _).mpr rfl),Tick.next,if_pos (by simp [h]),List.singleton_append]
  | cons r rs =>
    have ne : (rowFrames (r::rs)).length≠0 := fun v=>List.cons_ne_nil _ _ ((row_empty _).mp v)
    rw [if_neg ne,Tick.next,if_neg (by simp [h])]
    simp only [Tick.file,h,List.singleton_append]

theorem cells_length (a : Job) : a.cells.length=a.q.rows.length := by
  simp [Job.cells,Job.flags,Job.rowsBlock,mask]

def Job.tr (a : Job) (j : Nat) : Tick :=
  ⟨a.varsBlock,a.flags.drop j,a.q.rows.drop j,
    ((a.cells.take j).map Finset.card).sum,records (a.cells.take j)⟩

private theorem changes (a : Job) (j : Nat) : (a.tr j).next=a.tr (j+1) := by
  by_cases h:j<a.q.rows.length
  · have rr := List.drop_eq_getElem_cons h
    have f : j<a.flags.length := by simpa [Job.flags,Job.rowsBlock,mask] using h
    have ff := List.drop_eq_getElem_cons f
    have live : (a.tr j).rows.isEmpty=false := by change (a.q.rows.drop j).isEmpty=false;rw [rr];rfl
    have hc : j<a.cells.length := by rw [cells_length];exact h
    have cc := List.drop_eq_getElem_cons hc
    have v : (a.tr j).val=a.cells[j] := by
      have e : a.cells.drop j = List.zipWith (cell a.varsBlock) (a.flags.drop j) (a.q.rows.drop j) := by
        exact List.drop_zipWith
      rw [ff,rr,cc] at e
      have eq : a.cells[j] = cell a.varsBlock a.flags[j] a.q.rows[j] :=
        (List.cons.inj e).1
      change cell a.varsBlock ((a.flags.drop j).headD false) ((a.q.rows.drop j).headD [])=_
      rw [ff,rr]; exact eq.symm
    rw [Tick.next,if_neg (by simp [live])]
    change Tick.mk a.varsBlock (a.flags.drop j).tail (a.q.rows.drop j).tail
      (((a.cells.take j).map Finset.card).sum+(a.tr j).val.card)
      (records (a.cells.take j)++records [(a.tr j).val])=_
    rw [v,rr,ff]
    unfold Job.tr
    rw [List.take_succ_eq_append_getElem hc,List.map_append,List.sum_append,
      NativeSupportNormalize.records_append]
    rfl
  · have hr : a.q.rows.length≤j := Nat.le_of_not_gt h
    have hc : a.cells.length≤j := by rwa [cells_length]
    have hf : a.flags.length≤j := by simpa [Job.flags,Job.rowsBlock,mask] using hr
    have stop : (a.tr j).rows.isEmpty=true := by
      change (a.q.rows.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr hr];rfl
    rw [Tick.next,if_pos stop]
    simp [Job.tr,List.drop_eq_nil_iff.mpr hr,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le hr),
      List.drop_eq_nil_iff.mpr hf,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le hf),
      List.take_of_length_le hc,List.take_of_length_le (Nat.le_succ_of_le hc)]

private theorem rows_bound {n : Nat} (rs : List (List (Finset (Fin n)))) :
    rs.length≤(rowFrames rs).length := by
  induction rs with
  | nil => simp [rowFrames,serial]
  | cons r rs ih => rw [row_cons,len,List.length_cons];omega

private theorem tail_bound {n : Nat} (rs : List (List (Finset (Fin n)))) (j : Nat) :
    (rowFrames (rs.drop j)).length≤(rowFrames rs).length := by
  induction rs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,row_cons,len]
      exact (ih j).trans (Nat.le_add_left ..)

private theorem rec_len {n : Nat} (rs : List (Finset (Fin n))) :
    (records rs).length=rs.length*(2*n+1) := by
  induction rs with
  | nil => simp [records,serial]
  | cons r rs ih => simp [NativeSupportNormalize.records_cons,len,mask,ih,Nat.succ_mul,Nat.add_comm]

private theorem card_sum {n : Nat} (rs : List (Finset (Fin n))) :
    (rs.map Finset.card).sum≤rs.length*n := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h : r.card≤n := Finset.card_le_univ r |>.trans_eq (Fintype.card_fin n)
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add h ih

private theorem widths (a : Job) :
    a.q.n≤(a.tr 0).file.length ∧ a.q.rows.length≤(a.tr 0).file.length := by
  have h:=rows_bound a.q.rows
  simp only [Job.tr,Tick.file,len,Block.src,Job.varsBlock,tally,List.length_replicate,List.drop_zero]
  constructor <;> omega

private theorem sizes (a : Job) (j : Nat) :
    (a.tr j).file.length≤(a.tr 0).file.length+5*(a.tr 0).file.length*((a.tr 0).file.length+1) := by
  let s := (a.tr 0).file.length
  obtain ⟨hn,hm⟩ := widths a
  change a.q.n≤s at hn
  have hc : (a.cells.take j).length≤s := by
    have h : (a.cells.take j).length≤a.cells.length := by simp
    rw [cells_length] at h
    exact h.trans hm
  have f : (a.flags.drop j).length≤a.flags.length := by simp
  have r := tail_bound a.q.rows j
  have p := (card_sum (a.cells.take j)).trans (Nat.mul_le_mul hc hn)
  have e := Nat.mul_le_mul hc (show 2*a.q.n+1≤2*s+1 by omega)
  change (a.tr j).file.length ≤ s+5*s*(s+1)
  have hbase : s=2*(a.varsBlock.src).length+1+
      (2*(2*a.flags.length+1+(rowFrames a.q.rows).length)+1+(2*0+1+0)) := by
    simp [s,Job.tr,Tick.file,len,tally,records,serial]
  simp only [Job.tr,Tick.file,len,tally,List.length_replicate,rec_len,show a.varsBlock.n=a.q.n from rfl]
  -- The length prefix for the count and the emitted mask frame are charged separately.
  have ar' : 2*(s*s)+s*(2*s+1)≤5*s*(s+1) := by nlinarith
  omega

theorem actual_bucket : Computes Job.raw Job.out := by
  let N := fun a : Job=>a.q.rows.length+1
  let tr := fun (a : Job) j=>(a.tr j).file
  have tick : Computes (fun p : Σ a,Fin (N a)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (physical_step.reindex (fun p : Σ a,Fin (N a)=>p.1.tr p.2.val)).congr
    intro ⟨a,j⟩
    change (a.tr j.val).rows.isEmpty::(a.tr j.val).next.file=_
    rw [changes]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.q.rows.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have a_ := j.isLt
    dsimp [N] at *
    omega
  obtain ⟨B,e,poly⟩ : PolyBound (fun s=>s+1+5*s*(s+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have run_ := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (by
      intro a
      have b := (widths a).2
      have c := poly (a.tr 0).file.length
      dsimp only at c
      change a.q.rows.length+1≤B*((a.tr 0).file.length+1)^e
      omega) (by
      intro a j _
      exact (sizes a j).trans ((Nat.add_le_add_right (Nat.le_succ _) _).trans (poly (a.tr 0).file.length))) tick
  let p := copy Job.raw
  have m := p.second.computes.then_ (NativeIncidenceEnvelope.computes_row_tally.reindex Job.q)
  have dims₁ : Computes Job.raw (fun a=>a.rowsBlock.src) :=
    m.both (p.first.first.both p.first.second.first).computes
  have flags := dims₁.then_ (NativeBalancedBlock.computes_block_mask.reindex Job.rowsBlock)
  have dims₂ : Prints Job.raw (fun a=>a.varsBlock.src) :=
    p.second.first.both (p.first.first.both p.first.second.second)
  have start : Computes Job.raw (fun a=>tr a 0) := by
    apply (dims₂.computes.both ((flags.both p.second.second.computes).both
      (constant Job.raw (pair [] [])).computes)).congr
    intro a
    rfl
  have finish : Prints (fun a=>tr a (N a)) Job.out := by
    apply ((copy (fun a=>tr a (N a))).second.second).congr
    intro a
    have h : a.cells.length≤N a := by rw [cells_length];exact Nat.le_succ _
    simp [Job.tr,Job.out,Job.Ngh,List.take_of_length_le h]
  exact (start.then_ run_).then_ finish.computes

/-- All downstream incidence ranks must use this one list. It is
increasing original row ordinal, then original variable ordinal. -/
def listFrom {n : Nat} (row : Nat) : List (Finset (Fin n)) → List (Nat × Fin n)
  | [] => []
  | S::rest => ((List.finRange n).filter (fun v=>decide (v∈S))).map (fun v=>(row,v)) ++
    listFrom (row+1) rest

def Job.ordered (a : Job) := listFrom 0 a.cells

theorem ordered_count (a : Job) : a.ordered.length=a.Ngh := by
  have all_ (rs : List (Finset (Fin a.q.n))) (row : Nat) :
      (listFrom row rs).length=(rs.map Finset.card).sum := by
    induction rs generalizing row with
    | nil => rfl
    | cons S rs ih =>
      have w := NativeBalancedBlock.mask_card S
      unfold mask at w
      rw [List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter] at w
      change ((List.finRange a.q.n).filter (fun v=>decide (v∈S))).length=S.card at w
      simp [listFrom,w,ih]
  exact all_ a.cells 0

def lookup (a : Job) (r : Fin a.Ngh) : Nat × Fin a.q.n :=
  a.ordered.get ⟨r.val, by rw [ordered_count]; exact r.isLt⟩

/-- The paired endpoint records are projections of the same ranked
edge, not independent enumerations. This is a contract for the native
descriptor builder; that builder is a separate obligation. -/
def endpoints (a : Job) : List (Nat × Fin a.q.n) :=
  (List.finRange a.Ngh).map (lookup a)

theorem same_indexed (a : Job) : endpoints a=a.ordered := by
  apply List.ext_getElem
  · simpa [endpoints] using (ordered_count a).symm
  · intro i h h'
    unfold endpoints lookup
    simp only [List.getElem_map,List.getElem_finRange]
    rfl

#print axioms physical_step
#print axioms actual_bucket
#print axioms ordered_count
#print axioms same_indexed
end SharpETH.Compact.NativeBucket


