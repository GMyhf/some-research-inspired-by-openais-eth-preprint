import HighBranchRequest
import CanonicalContextMap

namespace SharpETH.HighLaunch
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records)
open SharpUpper.Canonical (serial frame frame_length encodeList pair_length)
open SharpUpper.Canonical.Physical.CPCursor
open SharpUpper.Canonical.Loop
set_option autoImplicit false
set_option warningAsError true

theorem exact_pair_length (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

abbrev Query.Row (q : Query) := List (Finset (Fin q.n))
def Query.encRow (q : Query) (r : q.Row) := encodeList mask r

def Query.raw (q : Query) (h : q.H→Bool) :=
  pair (mask (q.T h)) (pair (mask (q.F h)) (encodeList q.encRow q.rows))

abbrev Query.one (q : Query) (h : q.H→Bool) (r : q.Row) :=
  (LiveDomain.normalized (q.job h r)).map (LiveDomain.project (q.high h))

def Query.oneFrame (q : Query) (h : q.H→Bool) (r : q.Row) :=
  if (q.one h r).isEmpty then [] else pair (records (q.one h r)) []

structure RowsTick where
  q : Query
  h : q.H→Bool
  todo : List q.Row
  done_ : List Bool

def RowsTick.file (a : RowsTick) :=
  pair (mask (a.q.T a.h)) (pair (mask (a.q.F a.h))
    (pair (encodeList a.q.encRow a.todo) a.done_))

def RowsTick.next (a : RowsTick) : RowsTick :=
  if a.todo.isEmpty then a else
    ⟨a.q,a.h,a.todo.tail,a.done_++a.q.oneFrame a.h (a.todo.headD [])⟩

private theorem records_zero {n : ℕ} (r : List (Finset (Fin n))) :
    (records r).length=0 ↔ r=[] := by
  cases r with
  | nil => simp [records,serial]
  | cons r rs =>
    constructor
    · intro bad
      rw [NativeSupportNormalize.records_cons,exact_pair_length] at bad
      omega
    · intro bad; cases bad

theorem rows_step : Computes (fun a : RowsTick=>false::a.file)
    (fun a=>a.todo.isEmpty::a.next.file) := by
  let src := fun a : RowsTick=>false::a.file
  let p : Prints src RowsTick.file := dropOne (fun _=>false) RowsTick.file
  let T := p.first
  let F := p.second.first
  let L := p.second.second.first
  let out := p.second.second.second
  let body := fun a : RowsTick => bodyAfterTag a.q.encRow a.todo
  have drain : Prints src body := by
    obtain ⟨D,o,f,C,e,clk,h⟩ := dropOne (fun a : RowsTick=>headTag a.todo) body
    apply L.then_ (show Prints (fun a : RowsTick=>encodeList a.q.encRow a.todo) body from ?_)
    exact ⟨D,o,f,C,e,clk,by intro a; change f (Paper7.CircuitLanguages.Fields.word (encodeList a.q.encRow a.todo)) = _; rw [tag_exact]; exact h a⟩
  have stop : Prints src (fun a=>[a.todo.isEmpty]) := by
    apply (drain.ifEmpty (constant src [true]) (constant src [false])).congr
    rintro ⟨q,h,l,out⟩
    cases l <;> simp [body,bodyAfterTag,frame_length]
  have rawH := drain.then_ (escapedHead.prints.reindex body)
  have rawT := drain.then_ (escapedTail.prints.reindex body)
  have head : Prints src (fun a=>a.q.encRow (a.todo.headD [])) := by
    apply (drain.ifEmpty (constant src [false]) rawH).congr
    rintro ⟨q,h,l,out⟩
    cases l with
    | nil => rfl
    | cons r l =>
      have p : (bodyAfterTag q.encRow (r::l)).length≠0 := by simp [bodyAfterTag,frame_length]
      rw [if_neg p]
      exact head_exact _ _
  have tail : Prints src (fun a=>encodeList a.q.encRow a.todo.tail) := by
    apply (drain.ifEmpty (constant src [false]) rawT).congr
    rintro ⟨q,h,l,out⟩
    cases l with
    | nil => rfl
    | cons r l =>
      have p : (bodyAfterTag q.encRow (r::l)).length≠0 := by simp [bodyAfterTag,frame_length]
      rw [if_neg p]
      exact tail_exact _ _
  have step := (T.both (F.both head)).computes.then_
    (LiveDomain.computes_live_row.reindex (fun a : RowsTick=>a.q.job a.h (a.todo.headD [])))
  have framed : Computes src (fun a=>a.q.oneFrame a.h (a.todo.headD [])) := by
    let enc := fun a : RowsTick=>records (a.q.one a.h (a.todo.headD []))
    have v : Computes src enc := step
    apply (Computes.selectEmpty v (constant src []).computes (v.both (constant src []).computes)).congr
    intro a
    unfold enc Query.oneFrame
    have z := records_zero (a.q.one a.h (a.todo.headD []))
    by_cases zero : a.q.one a.h (a.todo.headD [])=[]
    · rw [if_pos (z.mpr zero),if_pos (List.isEmpty_iff.mpr zero)]
    · rw [if_neg (fun e=>zero (z.mp e)),if_neg (fun e=>zero (List.isEmpty_iff.mp e))]
  let launch := T.computes.both (F.computes.both (tail.computes.both (out.computes.append framed)))
  have live : Computes src (fun a=>a.next.file) := by
    apply (Computes.selectEmpty drain.computes p.computes launch).congr
    rintro ⟨q,h,l,out⟩
    cases l with
    | nil => rfl
    | cons r l => simp [RowsTick.next,RowsTick.file,body,bodyAfterTag,frame_length]
  exact stop.computes.append live

#print axioms rows_step
end SharpETH.HighLaunch
