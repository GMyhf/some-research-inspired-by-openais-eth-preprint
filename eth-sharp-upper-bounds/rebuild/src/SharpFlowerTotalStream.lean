import SharpFlowerStreamChoice

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

/-- The canonical bitmap/compact-row equivalence is proof-only. No compact
rows, row count, branch tag, or leaf count are supplied on the input. -/
structure TotalStream (k : ℕ) where
  current : CurrentCodec k
  mpos : 0<current.M
  rest : Word
  addition : Addition
  tailFit : current.tail_=pair rest (mask addition.width addition.old)
  inhabited : (0<current.request.rawRows.normal.length) ↔ true∈current.bitmap

namespace TotalStream
variable {k : ℕ}

def lf (a : TotalStream k) : StreamLeaf :=
  ⟨a.current.header,a.current.fuel,a.current.bitmap,a.rest,a.addition⟩
def input (a : TotalStream k) : Word := a.lf.input
def ready (a : TotalStream k) : Prop := 0<a.current.fuel ∧ true∈a.current.bitmap
instance (a : TotalStream k) : Decidable a.ready := inferInstanceAs (Decidable (_ ∧ _))
def positive (a : TotalStream k) (h : a.ready) : StreamChoice k :=
  ⟨⟨a.current,h.1,a.mpos,a.inhabited.mpr h.2⟩,a.rest,a.addition,a.tailFit⟩
def output (a : TotalStream k) : Word := if h:a.ready then (a.positive h).output else a.lf.output

/-- For lawful bitmaps the physical raw-bit test is equivalent to nonempty
decoded compact rows. Incomplete alias representations are not assumed. -/
theorem visible_nonempty (x : AnyBitmap k)
    (wide : ∀ C∈x.rows, (C : Finset (Fin x.slots)).card≤k)
    (reduced : ∀ C∈x.rows, ∀ D∈x.rows, ¬D ⊂ C) :
    0<x.reverseRaw.rawRows.normal.length ↔ true∈x.vector := by
  have eq := (x.compact_roundtrip wide reduced).2
  constructor
  · intro h
    cases e:x.reverseRaw.rawRows.normal with
    | nil => simp [e] at h
    | cons C Cs =>
      have present : C∈x.rows := (eq C).mp (by simp [e])
      obtain ⟨j,bound,which⟩ := rank_covers C (wide C present)
      apply List.mem_map.mpr
      refine ⟨j,List.mem_range.mpr bound,?_⟩
      apply decide_eq_true
      change heart k ⟨j,x.slots⟩ ∈ x.rows
      have rank : heart k ⟨j,x.slots⟩ = C := which
      rw [rank]
      exact present
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_map.mp h
    exact List.length_pos_of_mem ((eq _).mpr (of_decide_eq_true hj))

def ofImage (vars M fuel : ℕ) (mpos : 0<M) (rest : Word) (addition : Addition)
    (rows : List (Finset (Fin (2*vars)))) (wide : ∀ C∈rows, (C : Finset (Fin (2*vars))).card≤k)
    (reduced : ∀ C∈rows, ∀ D∈rows, ¬D ⊂ C) : TotalStream k :=
  let x : AnyBitmap k := ⟨2*vars,rows⟩
  ⟨⟨vars,M,fuel,x.vector,x.len,pair rest (mask addition.width addition.old)⟩,
    mpos,rest,addition,rfl,visible_nonempty x wide reduced⟩

#print axioms visible_nonempty
private def retainTrue (b : Bool) : Word := if b then [true] else []
private theorem retain_nil (w : Word) : (w.flatMap retainTrue)=[] ↔ true∉w := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [retainTrue,ih]

private theorem tag (k : ℕ) :
    Prints (input (k:=k)) (fun a=>decide a.ready::a.input) := by
  let s := input (k:=k)
  have v : Prints s (fun a=>stateFile a.current.header
      (pair (pair (tally a.current.fuel) a.current.bitmap) a.rest)
      (mask a.addition.width a.addition.old)) := dropOne _ _
  have fuel : Prints s (fun a=>tally a.current.fuel) := v.second.first.first.first
  have bitmap : Prints s (fun a=>a.current.bitmap) := v.second.first.first.second
  have mark_ := bitmap.then_ (substitute (fun a : TotalStream k=>a.current.bitmap) retainTrue)
  have live_ : Prints s (fun a=>[decide a.ready]) := by
    apply (fuel.ifEmpty (constant s [false])
      (mark_.ifEmpty (constant s [false]) (constant s [true]))).congr
    intro a
    have scanZero : (a.current.bitmap.flatMap retainTrue).length=0 ↔ true∉a.current.bitmap :=
      List.length_eq_zero_iff.trans (retain_nil _)
    by_cases f:a.current.fuel=0
    · simp [tally,f,ready]
    · by_cases good : true∈a.current.bitmap
      · simp [tally,f,Nat.pos_of_ne_zero f,ready,good,-List.length_flatMap,scanZero]
      · simp [tally,f,ready,good,-List.length_flatMap,scanZero]
  exact live_.append (copy s)

/-- Fully measured dispatch on the serialized pending-stack ABI. The
zero-fuel and no-row routes send the actual leaf query without scanning,
and the remaining route calls the existing real numeric selector. -/
theorem actual_total_search (k : ℕ) :
    ∃ Z : Routine, ∃ C c B b L l : ℕ, ∃ GT GW : StreamChoice k→ℕ, ∃ T W : TotalStream k→ℕ,
      (∀ a (hp : a.ready), T a ≤ GT (a.positive hp) ∧ W a=GW (a.positive hp)) ∧
      (∀ a, ¬a.ready → T a ≤ L*(a.input.length+1)^l ∧ W a=T a) ∧
      ∀ a : TotalStream k, let P := C*(a.input.length+1)^c
        let Q := B*(a.input.length+1)^b
        ∃ t≤P+1+Q+T a, Z.takes a.input a.output t (max P (Q+W a)) := by
  obtain ⟨D,d,GT,GW,solve⟩ := StreamChoice.actual_search k
  obtain ⟨R,r,L,l,simple⟩ := (StreamLeaf.actual_leaf_adapter.reindex (lf (k:=k))).returns
  let yes : Routine := ⟨D,d⟩
  let no : Routine := ⟨R,r⟩
  have branch (x : TotalStream k) :
      ∃ t W, (if decide x.ready then yes else no).takes x.input x.output t W ∧
        (∀ hp : x.ready,t≤GT (x.positive hp) ∧ W=GW (x.positive hp)) ∧
        (¬x.ready → t≤L*(x.input.length+1)^l ∧ W=t) := by
    by_cases h:x.ready
    · rw [if_pos (decide_eq_true h)]
      obtain ⟨u,hu,out⟩ := solve (x.positive h)
      refine ⟨u,GW (x.positive h),?_,fun _=>⟨hu,rfl⟩,fun no=> (no h).elim⟩
      simpa only [yes,output,dif_pos h,Routine.takes] using out
    · rw [if_neg (fun e=>h (of_decide_eq_true e))]
      obtain ⟨u,hu,out⟩ := simple x
      refine ⟨u,u,?_,fun hp=> (h hp).elim,fun _=>⟨hu,rfl⟩⟩
      simpa only [no,output,dif_neg h,Routine.takes,input] using out
  choose time room run using branch
  obtain ⟨M,B,b,router⟩ := marked no yes
  obtain ⟨Z,o,C,c,start⟩ := forward (tag k) M.device M.out
  refine ⟨⟨Z,o⟩,C,c,B,b,L,l,GT,GW,time,room,fun x hp=>(run x).2.1 hp,fun x hp=>(run x).2.2 hp,?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := router (decide x.ready) x.input x.output (time x) (room x) (run x).1
  obtain ⟨v,hv,ans⟩ := start x (Fields.word x.output) u _ ret
  exact ⟨v,by omega,ans⟩
theorem no_scan_on_zero (a : TotalStream k) (zero : a.current.fuel=0) :
    a.output=a.lf.output := dif_neg (fun h=>Nat.ne_of_gt h.1 zero)

theorem no_scan_on_empty (a : TotalStream k)
    (zero : a.current.request.rawRows.normal=[]) : a.output=a.lf.output := by
  apply dif_neg
  intro h
  have nonempty := a.inhabited.mpr h.2
  simp [zero] at nonempty

open Paper7.MainSparse in
theorem vacant_counts {V : Type} [Fintype V] [DecidableEq V] :
    weight (∅ : Form V) (fun _=>(1 : ℕ))=2^Fintype.card V ∧
      weight ({∅} : Form V) (fun _=>(1 : ℕ))=0 := by
  simp [weight,models,sat]

#print axioms no_scan_on_zero
#print axioms no_scan_on_empty
#print axioms vacant_counts
#print axioms actual_total_search
end TotalStream
end ETHSharpOuter.SparseDfs.Flower





