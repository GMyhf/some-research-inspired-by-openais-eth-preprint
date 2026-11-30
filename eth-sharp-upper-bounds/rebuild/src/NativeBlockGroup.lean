import NativePackedPairReady
import NativeWordPrefix
import CanonicalLoop
import Paper7.NativeDfsComparedFields

/-! Bounded group machine linking several paired compact blocks.
A single original native port word is shared; only static per-block
metadata is stored in the prepared archive. Invalid replies never
contribute physical payload bits, and any invalid rank rejects the group. -/
noncomputable section
namespace SharpETH.Compact.NativeBlockGroup
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open SharpUpper.Canonical.Loop
open NativePackedPair

structure Group (right : Bool) where
  countMore : Nat
  raw : List Bool
  block : Fin (countMore+1)→Job
  width : Fin (countMore+1)→Nat
  fit : ∀i,width i≤(block i).N
  same : ∀i,(if right then NativePortFilter.LeftPair.rightActual (block i).port
                  else NativePortFilter.LeftPair.leftActual (block i).port) =
    pair ((if right then NativePortFilter.LeftPair.selector (block i).port.swap
                   else NativePortFilter.LeftPair.selector (block i).port)) raw

variable {right : Bool}

def Group.n (g : Group right) := g.countMore+1
def Group.selector (g : Group right) (i : Fin g.n) :=
  if right then NativePortFilter.LeftPair.selector (g.block i).port.swap
  else NativePortFilter.LeftPair.selector (g.block i).port

def Group.row (g : Group right) (i : Fin g.n) :=
  pair (tally (g.block i).N) (pair (tally (g.block i).d)
    (pair (g.selector i) (tally (g.width i))))

def Group.frames (g : Group right) : List (Frame g.n) :=
  (List.finRange g.n).map (fun i=>(TrackedLocalCall.key g.countMore i.val,g.row i))

def Group.bank (g : Group right) := book g.frames
def Group.source (g : Group right) := pair (tally g.n) (pair g.bank g.raw)

theorem lookup_row (g : Group right) (i : Fin g.n) :
    read_ (TrackedLocalCall.key g.countMore i.val) g.frames = g.row i := by
  have h (ls : List (Fin g.n)) (nd : ls.Nodup) :
      read_ (TrackedLocalCall.key g.countMore i.val)
        (ls.map (fun j=>(TrackedLocalCall.key g.countMore j.val,g.row j))) =
          if i∈ls then g.row i else [] := by
    induction ls with
    | nil => rfl
    | cons j js ih =>
      change (if TrackedLocalCall.key g.countMore i.val=TrackedLocalCall.key g.countMore j.val
        then g.row j else []) ++ read_ _ _ = _
      rw [ih nd.of_cons]
      by_cases e : i=j
      · subst j
        simp [(List.nodup_cons.mp nd).1]
      · have k : TrackedLocalCall.key g.countMore i.val≠TrackedLocalCall.key g.countMore j.val := by
          intro h
          apply e
          apply Fin.ext
          exact (TrackedLocalCall.key_eq _ _ _
            (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)).mp h
        rw [if_neg k]
        simp [e]
  unfold Group.frames
  rw [h _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

def code (g : Group right) (i : Fin g.n) := (g.block i).block.answer
def good (g : Group right) (i : Fin g.n) := (code g i).headD false
def tail (g : Group right) (i : Fin g.n) := (code g i).tail.take (g.width i)

theorem code_cons (g : Group right) (i : Fin g.n) :
    code g i = good g i :: (code g i).tail := by
  change code g i = (code g i).headD false :: (code g i).tail
  unfold code NativeBlockDecode.Job.answer
  cases ChoiceWord.decodePorts (g.block i).block.N (g.block i).block.d (g.block i).block.raw <;> rfl

theorem rejected_no_data (g : Group right) (i : Fin g.n) (h : good g i=false) :
    tail g i=[] := by
  unfold good code NativeBlockDecode.Job.answer at h
  unfold tail code NativeBlockDecode.Job.answer
  split <;> simp_all

def contents (g : Group right) : Nat→List Bool×List Bool
  | 0 => ([],[])
  | j+1 =>
    let old := contents g j
    if h : j<g.n then (old.1++[good g ⟨j,h⟩],old.2++tail g ⟨j,h⟩) else old

def Group.state (g : Group right) (i : Nat) :=
  pair g.source (pair (tally i) (pair (contents g i).1 (contents g i).2))

abbrev Site (r : Bool) := Σ g : Group r, Fin g.n
def Site.src (s : Site right) := false::s.1.state s.2.val

theorem row_reader (right : Bool) :
    Prints (Site.src (right:=right)) (fun s=>s.1.row s.2) := by
  let s := dropOne (fun _ : Site right=>false) (fun x=>x.1.state x.2.val)
  have n : Prints Site.src (fun p : Site right=>tally (p.1.countMore+1)) := s.first.first
  have i : Prints Site.src (fun p : Site right=>tally p.2.val) := s.second.first
  have labels := PascalFrame.cut n i (fun p=>Nat.le_of_lt_succ p.2.isLt)
  have dat : Prints Site.src (fun p : Site right=>p.1.bank) := s.first.second.first
  apply ((labels.both dat).then_ (read_book (fun p : Site right=>p.1.n)
    (fun p=>TrackedLocalCall.key p.1.countMore p.2.val) (fun p=>p.1.frames))).congr
  intro p
  exact lookup_row _ _

theorem block_call (right : Bool) :
    Computes (Site.src (right:=right)) (fun s => code s.1 s.2) := by
  let s := dropOne (fun _ : Site right=>false) (fun x=>x.1.state x.2.val)
  let o := row_reader right
  have params := o.first.both o.second.first
  have ports : Prints Site.src (fun z : Site right=> pair (z.1.selector z.2) z.1.raw) :=
    o.second.second.first.both s.first.second.second
  have load_ : Prints Site.src (fun z : Site right=> (z.1.block z.2).rawAsk right) := by
    apply (params.both ports).congr
    intro z
    unfold Job.rawAsk
    congr 1
    cases right <;> exact (z.1.same z.2).symm
  exact load_.computes.then_ ((measured right).reindex (fun z : Site right=>z.1.block z.2))

theorem one_step (right : Bool) :
    Computes (Site.src (right:=right)) (fun s => decide (s.2.val+1=s.1.n)::s.1.state (s.2.val+1)) := by
  let opts := block_call right
  let s := dropOne (fun _ : Site right=>false) (fun x=>x.1.state x.2.val)
  have src := s.first
  let n := src.first
  let index := s.second.first
  let tags := s.second.second.first
  let data := s.second.second.second
  have limit := (row_reader right).second.second.second
  have split_ : Computes (Site.src (right:=right))
      (fun z => good z.1 z.2 :: (code z.1 z.2).tail) :=
    opts.congr (fun z=>code_cons _ _)
  have mark := split_.then_ ((NativeDfsLeaf.MaskFile.takeBit
    (fun z : Site right=>good z.1 z.2) (fun z=>(code z.1 z.2).tail)).computes)
  have remaining := split_.then_ ((dropOne
    (fun z : Site right=>good z.1 z.2) (fun z=>(code z.1 z.2).tail)).computes)
  let selection := fun z : Site right => NativeWordPrefix.Input.mk
    (z.1.width z.2) (code z.1 z.2).tail
  have clipped : Computes (Site.src (right:=right)) (fun z=>tail z.1 z.2) :=
    (limit.computes.both remaining).then_ ((NativeWordPrefix.print_prefix.reindex selection).computes)
  have left := ActualPascal.diff n index.successor
  have flag : Prints (Site.src (right:=right)) (fun z=>[decide (z.2.val+1=z.1.n)]) := by
    apply (left.ifEmpty (constant Site.src [true]) (constant Site.src [false])).congr
    intro z
    have h := z.2.isLt
    have e : z.1.n-(z.2.val+1)=0 ↔ z.2.val+1=z.1.n := by omega
    simp only [tally,List.length_replicate,e]
    split <;> simp_all
  let new := (tags.computes.append mark).both (data.computes.append clipped)
  let out := src.computes.both (index.successor.computes.both new)
  apply (flag.computes.append out).congr
  intro z
  unfold Group.state
  rw [contents, dif_pos z.2.isLt]
  rfl

private theorem stamp_le_flatmap {A : Type} (f : A→List Bool) (i : A) (ls : List A)
    (h : i∈ls) : (f i).length≤(ls.flatMap f).length := by
  induction ls with
  | nil => simp at h
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | live
    · omega
    · have s := ih live
      omega

theorem width_input (g : Group right) (i : Fin g.n) : g.width i≤g.source.length := by
  let u : Frame g.n := (TrackedLocalCall.key g.countMore i.val,g.row i)
  have e : u∈g.frames := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have M := stamp_le_flatmap (fun f : Frame g.n => stamp (List.ofFn f.1) f.2) u g.frames e
  have t : g.width i≤(g.row i).length := by
    simp only [Group.row,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  have r : (g.row i).length≤(stamp (List.ofFn u.1) u.2).length := by
    rw [row_cost]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b : (stamp (List.ofFn u.1) u.2).length≤g.bank.length := M
  have y : g.bank.length≤g.source.length := by
    simp only [Group.source,NativeDfsLeaf.Product.pair_size]
    omega
  exact t.trans (r.trans (b.trans y))

theorem contents_bound (g : Group right) (i : Nat) :
    ((contents g i).1.length ≤ i) ∧ ((contents g i).2.length ≤ i*g.source.length) := by
  induction i with
  | zero => simp [contents]
  | succ i ih =>
    rw [contents]
    split
    · rename_i hi
      have c : (tail g ⟨i,hi⟩).length≤g.width ⟨i,hi⟩ := by
        simp [tail]
      have p := c.trans (width_input g ⟨i,hi⟩)
      simp only [List.length_append,List.length_singleton,Nat.succ_mul]
      exact ⟨by omega,Nat.add_le_add ih.2 p⟩
    · exact ⟨by omega,ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theorem computes_group (right : Bool) :
    Computes (fun g : Group right=>g.state 0) (fun g=>g.state g.n) := by
  have n_le (g : Group right) : g.n≤g.source.length := by
    simp only [Group.source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  have shape (g : Group right) (j : Nat) :
      (g.state j).length = 2*g.source.length + 2*j + 2*(contents g j).1.length +
        (contents g j).2.length + 3 := by
    simp only [Group.state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  apply computes_trajectory (fun g : Group right=>g.n) Group.state
    (fun _=>Nat.zero_lt_succ _) (B:=16) (e:=2)
  · intro g
    rw [shape]
    simp only [contents,List.length_nil,Nat.mul_zero,Nat.add_zero]
    have b := n_le g
    nlinarith
  · intro g j hj
    rw [shape,shape]
    simp only [contents,List.length_nil,Nat.mul_zero,Nat.add_zero]
    obtain ⟨tags,data⟩ := contents_bound g j
    have b := n_le g
    have records := Nat.mul_le_mul_right g.source.length (hj.trans b)
    nlinarith
  · exact one_step right

def Group.result (g : Group right) :=
  if false ∈ (contents g g.n).1 then [false] else true::(contents g g.n).2

private theorem empty_iff (bs : List Bool) :
    (bs.flatMap (fun b=>if b then [] else [true])).length=0 ↔ false∉bs := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    cases a
    · simp only [List.flatMap_cons,Bool.false_eq_true,if_false,List.singleton_append,
        List.length_cons,Nat.succ_ne_zero,List.mem_cons,true_or,not_true_eq_false]
    · rw [List.flatMap_cons,if_pos rfl,List.nil_append,ih]
      simp

theorem decoded (right : Bool) : Computes (Group.source (right:=right)) Group.result := by
  let src := copy (Group.source (right:=right))
  have zero : Prints (Group.source (right:=right)) (fun g=>g.state 0) :=
    src.both ((constant _ []).both ((constant _ []).both (constant _ [])))
  have last := copy (fun g : Group right=>g.state g.n)
  let tags := last.second.second.first
  let data := last.second.second.second
  let bad := tags.then_ (substitute (fun g : Group right=>(contents g g.n).1)
    (fun b=>if b then [] else [true]))
  let yes := data.tag true
  have fin : Prints (fun g : Group right=>g.state g.n) Group.result := by
    apply (bad.ifEmpty yes (constant _ [false])).congr
    intro g
    unfold Group.result
    simp only [empty_iff]
    by_cases h : false∈(contents g g.n).1 <;> simp [h]
  exact (zero.computes.then_ (computes_group right)).then_ fin.computes

theorem tags_mem (g : Group right) (j : Nat) (b : Bool) :
    b∈(contents g j).1 ↔ ∃i : Fin g.n,i.val<j ∧ good g i=b := by
  induction j with
  | zero => simp [contents]
  | succ j ih =>
    by_cases h : j<g.n
    · rw [contents,dif_pos h]
      simp only [List.mem_append,ih,List.mem_singleton]
      constructor
      · rintro (⟨i,le,eq⟩ | eq)
        · exact ⟨i, by omega,eq⟩
        · exact ⟨⟨j,h⟩, Nat.lt_succ_self _,eq.symm⟩
      · rintro ⟨i,le,eq⟩
        by_cases lt : i.val<j
        · exact Or.inl ⟨i,lt,eq⟩
        · have e : i=(⟨j,h⟩ : Fin g.n) := Fin.ext (by change i.val=j; omega)
          exact Or.inr (by rw [←e,eq])
    · rw [contents,dif_neg h,ih]
      constructor
      · rintro ⟨i,lt,eq⟩
        exact ⟨i,by omega,eq⟩
      · rintro ⟨i,lt,eq⟩
        have le := i.isLt
        exact ⟨i,by omega,eq⟩

theorem invalid_iff (g : Group right) :
    g.result=[false] ↔ ∃i : Fin g.n, good g i=false := by
  unfold Group.result
  have e := tags_mem g g.n false
  simp only [Fin.isLt,true_and] at e
  by_cases yes : false∈(contents g g.n).1
  · simp [yes,e.mp yes]
  · rw [if_neg yes]
    constructor
    · intro impossible
      have contradiction := (List.cons.inj impossible).1
      cases contradiction
    · intro found
      exact False.elim (yes (e.mpr found))

#print axioms tags_mem
#print axioms invalid_iff
#print axioms width_input
#print axioms contents_bound
#print axioms computes_group
#print axioms decoded
#print axioms lookup_row
#print axioms rejected_no_data
#print axioms row_reader
#print axioms block_call
#print axioms one_step
end SharpETH.Compact.NativeBlockGroup
