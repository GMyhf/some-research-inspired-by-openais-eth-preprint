import SharpFlowerCanonicalSourceRow
import SharpFlowerBareSchedule
import SharpFlowerLocalPolynomial

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalSource
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

private theorem framed (w : Word) :
    SharpUpper.Canonical.frame w=(w.flatMap (fun b=>[true,b]))++[false] := by
  induction w with
  | nil=>rfl
  | cons b bs ih => simp only [SharpUpper.Canonical.frame,ih,List.flatMap_cons,List.cons_append,
    List.nil_append]

private theorem frame_printer {α : Type} (s : α→Word) :
    Prints s (fun x=>SharpUpper.Canonical.frame (s x)) := by
  apply ((substitute s (fun b=>[true,b])).append (constant s [false])).congr
  intro x
  exact (framed (s x)).symm

def encodeRow (r : UnitsRequest) : Word := SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary (codes r)
def rowPiece (r : UnitsRequest) : Word := true::SharpUpper.Canonical.frame (encodeRow r)

private theorem all_as_pieces (rows : List UnitsRequest) :
    SharpUpper.Canonical.encodeList (SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary) (rows.map codes) =
      rows.flatMap rowPiece++[false] := by
  induction rows with
  | nil=>rfl
  | cons r rs ih =>
    simp only [List.map_cons,SharpUpper.Canonical.encodeList,List.flatMap_cons,rowPiece,encodeRow,
      List.cons_append,List.append_assoc,ih]

def codesRows (x : BareRaw) : SharpUpper.Canonical.Rows :=
  x.rows.map (fun r=>codes ⟨x.vars,r⟩)

def prefix_ {n : ℕ} (r : List (Finset (Fin (2*n)))) : Word :=
  r.flatMap (fun row=>rowPiece ⟨n,row⟩)

theorem source_eq (x : BareRaw) :
    SharpUpper.Canonical.source x.vars (codesRows x)=
      (tally x.vars++[false]) ++ (prefix_ x.rows++[false]) := by
  have rows := all_as_pieces (x.rows.map (fun r : Finset (Fin (2*x.vars)) => (⟨x.vars,r⟩ : UnitsRequest)))
  rw [List.map_map,List.flatMap_map] at rows
  exact congrArg (fun tail=>(tally x.vars++[false])++tail) rows

structure Tick where
  r : UnitsRequest
  todo : List (Finset (Fin (2*r.vars)))
  doneRows : List (Finset (Fin (2*r.vars)))

namespace Tick
def input (x : Tick) : Word := false::pair (tally x.r.vars)
  (pair (records (x.r.H::x.todo)) (prefix_ x.doneRows))
def output (x : Tick) : Word := x.todo.isEmpty::pair (tally x.r.vars)
  (pair (records x.todo) (prefix_ (x.doneRows++[x.r.H])))

theorem actual : Prints input output := by
  let s:=input
  have w : Prints s (fun x=>pair (tally x.r.vars)
    (pair (pair (x.r.input) (records x.todo)) (prefix_ x.doneRows))) := dropOne _ _
  have row := (w.first.both w.second.first.first).then_ (actual_row.reindex Tick.r)
  have out := (row.then_ ((frame_printer encodeRow).reindex Tick.r)).tag true
  have future := w.second.first.second
  have done_ : Prints s (fun x=>[x.todo.isEmpty]) := by
    apply (future.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.todo with
    | nil=>rfl
    | cons R Rs=>
      change (if (Fields.unary (bits R).length ++ (bits R ++ records Rs)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  have push : Prints s (fun x=>prefix_ (x.doneRows++[x.r.H])) := by
    apply (w.second.second.append out).congr
    intro x
    unfold prefix_ rowPiece
    have e : (⟨x.r.vars,x.r.H⟩ : UnitsRequest)=x.r := by cases x.r;rfl
    simp only [List.flatMap_append,List.flatMap_singleton,Function.comp_apply,e]
  exact done_.append (w.first.both (future.both push))
end Tick

def live (x : BareRaw) (j : ℕ) : Word :=
  pair (tally x.vars) (pair (records (x.rows.drop j)) (prefix_ (x.rows.take j)))
def stage (x : BareRaw) (j : ℕ) (h:j<x.rows.length) : Tick :=
  ⟨⟨x.vars,x.rows[j]⟩,x.rows.drop (j+1),x.rows.take j⟩

theorem event (x : BareRaw) (j : ℕ) (h:j<x.rows.length) :
    (stage x j h).input=false::live x j ∧
    (stage x j h).output=decide (x.rows.length≤j+1)::live x (j+1) := by
  have flag : (x.rows.drop (j+1)).isEmpty=decide (x.rows.length≤j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,List.drop_eq_nil_iff,decide_eq_true_eq]
  constructor
  · unfold stage Tick.input live
    rw [List.drop_eq_getElem_cons h]
  · unfold stage Tick.output live
    rw [flag,List.take_succ_eq_append_getElem h]

private theorem bootstrap : Prints BareRaw.input (fun x=>live x 0) := by
  have t : Prints BareRaw.input (fun x=>tally x.vars) := fst_ _ _
  have r : Prints BareRaw.input (fun x=>records x.rows) := snd_ _ _
  exact t.both (r.both (constant BareRaw.input []))

private theorem release : Prints (fun x=>live x x.rows.length)
    (fun x=>SharpUpper.Canonical.source x.vars (codesRows x)) := by
  let s:=fun x : BareRaw=>live x x.rows.length
  have vars : Prints s (fun x=>tally x.vars) := fst_ _ _
  have done_ : Prints s (fun x=>prefix_ (x.rows.take x.rows.length)) := (snd_ _ _).second
  apply ((vars.append (constant s [false])).append (done_.append (constant s [false]))).congr
  intro x
  rw [source_eq,List.take_length]

/-- Measured complete nonempty bare literal-mask file to exact sender file,
with every row and every output bit physically written. -/
theorem nonempty_emit :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e B b : ℕ, ∀ x : BareRaw, 0<x.rows.length →
      let N:=x.rows.length
      let T:=fun j=>A*((false::live x j).length+1)^a
      let fixed:=K*((live x 0).length+(live x N).length+1)^e
      let extra:=B*(x.input.length+(live x N).length+1)^b
      ∃ t≤extra+fixed+spent (live x) T N,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word (SharpUpper.Canonical.source x.vars (codesRows x))) t
          (extra+max fixed (spaceAt (live x) T N)) := by
  classical
  obtain ⟨D,d,A,a,tick⟩:=Tick.actual.returns
  obtain ⟨E,e,K,k,walk⟩:=original D d
  have post : Prints (fun x : BareRaw=>pair (live x x.rows.length) x.input)
      (fun x=>SharpUpper.Canonical.source x.vars (codesRows x)) :=
    (fst_ _ _).then_ release
  obtain ⟨Z,o,B,b,go⟩:=callback bootstrap post E e
  refine ⟨Z,o,A,a,K,k,B,b,?_⟩
  intro x pos
  let N:=x.rows.length
  let nextBool:=fun j=>decide (N≤j)
  let T:=fun j=>A*((false::live x j).length+1)^a
  have each (j : ℕ) (h:j<N) : ∃ s≤T j,
      FileCall.Returns D d (Fields.word (false::live x j))
        (Fields.word (nextBool (j+1)::live x (j+1))) s (T j) := by
    obtain ⟨t,ht,r⟩:=tick (stage x j h)
    rw [(event x j h).1] at ht r
    rw [(event x j h).2] at r
    exact ⟨t,ht,space_mono r ht⟩
  let S:=fun j=>if h:j<N then (each j h).choose else 0
  have cert : Runs D d N (live x) S T nextBool := by
    refine ⟨by simp [nextBool,N,pos.ne'],by simp [nextBool],?_⟩
    intro j h
    exact ⟨by simp [nextBool,not_le.mpr h],
      by simpa only [S,dif_pos h] using (each j h).choose_spec.2⟩
  have paid : spent (live x) S N≤spent (live x) T N :=
    ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>by
      simpa only [S,dif_pos h] using (each j h).choose_spec.1)
  obtain ⟨t,ht,r⟩:=walk N (live x) S T nextBool cert
  obtain ⟨u,hu,done_⟩:=go x t _ r
  refine ⟨u,?_,done_⟩
  change t≤K*((live x 0).length+(live x N).length+1)^k+spent (live x) S N at ht
  change u≤B*(x.input.length+(live x N).length+1)^b+t at hu
  change u≤B*(x.input.length+(live x N).length+1)^b+
    K*((live x 0).length+(live x N).length+1)^k+spent (live x) T N
  omega

#print axioms nonempty_emit
end ETHSharpOuter.SparseDfs.Flower.CanonicalSource
