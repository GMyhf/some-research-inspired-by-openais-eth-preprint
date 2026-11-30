import SharpFlowerResourcePoly
import SharpFlowerBareSchedule

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafBypass
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask choose)
open Paper7.NativeBinary

private theorem mask_onehot (n : ℕ) :
    mask (n+1) (2^n)=List.replicate n false++[true] := by
  change BitStream.low (n+1) (2^n) []=_
  induction n with
  | zero=>rfl
  | succ n ih =>
    have b : (2:ℕ)^(n+1)%2=0 := by rw [pow_succ]; omega
    have d : (2:ℕ)^(n+1)/2=2^n := by rw [pow_succ]; omega
    change decide ((2:ℕ)^(n+1)%2=1)::BitStream.low (n+1) ((2:ℕ)^(n+1)/2) []=_
    rw [b,d,ih]
    simp [List.replicate_succ]

private def retain (x : Bool) : Word := if x then [true] else []

private theorem no_ones : ∀ w : Word, (w.flatMap retain)=[] ↔ true∉w
  | [] => by simp
  | b::bs => by cases b <;> simp [retain,no_ones bs]

private theorem bits_has_no_ones {n : ℕ} (C : Finset (Fin n)) :
    true∉bits C ↔ C=∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j mem
    apply h
    change true∈List.ofFn (fun i : Fin n=>decide (i∈C))
    exact List.mem_ofFn.mpr ⟨j,decide_eq_true mem⟩
  · rintro rfl
    simp [bits]

/-- Expected output wire of the actual leaf gate. False means a completed
count word, true forwards the original literal-mask bytes to the sender.
No leaf count parameter is present in either input. -/
def result (x : BareRaw) : Word :=
  match x.rows.head? with
  | none=>pair [false] (mask (x.vars+1) (2^x.vars))
  | some C=>if C=∅ then pair [false] (mask (x.vars+1) 0) else pair [true] x.input

def Continue (x : BareRaw) : Prop := ∃ C, x.rows.head?=some C ∧ C≠∅

private def row0 (x : {x : BareRaw // x.rows.isEmpty=false}) :
    Finset (Fin (2*x.val.vars)) := x.val.rows.head (by
      intro h
      have p : x.val.rows.isEmpty=true := List.isEmpty_iff.mpr h
      rw [x.prop] at p
      contradiction)

private theorem head_shape (x : {x : BareRaw // x.rows.isEmpty=false}) :
    x.val.rows = row0 x :: x.val.rows.tail := by
  cases x with
  | mk x hx =>
    cases x with
    | mk n r =>
      cases r with
      | nil=>simp at hx
      | cons=>rfl

private theorem nonempty :
    Prints (fun x : {x : BareRaw // x.rows.isEmpty=false}=>x.val.input) (fun x=>result x.val) := by
  let T:={x : BareRaw // x.rows.isEmpty=false}
  let s:=fun x : T=>x.val.input
  have n : Prints s (fun x=>tally x.val.vars) := fst_ _ _
  have d : Prints s (fun x=>pair (bits (row0 x)) (records x.val.rows.tail)) := by
    apply (snd_ (fun x : T=>tally x.val.vars) (fun x=>records x.val.rows)).congr
    intro x
    conv_lhs => rw [head_shape x]
    rfl
  have present := d.first.then_ (substitute (fun x : T=>bits (row0 x)) retain)
  have test : Prints s (fun x=>[decide (row0 x=∅)]) := by
    apply (present.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    have same : ((bits (row0 x)).flatMap retain).length=0 ↔ row0 x=∅ :=
      List.length_eq_zero_iff.trans ((no_ones _).trans (bits_has_no_ones _))
    change (if ((bits (row0 x)).flatMap retain).length=0 then [true] else [false])=[decide (row0 x=∅)]
    by_cases q:row0 x=∅
    · rw [if_pos (same.mpr q)]
      simp [q]
    · rw [if_neg (fun h=>q (same.mp h))]
      simp [q]
  have zs : Prints s (fun x=>mask (x.val.vars+1) 0) := by
    have u := n.append (constant s [true])
    apply (u.then_ (substitute (fun x : T=>tally x.val.vars++[true]) (fun _=>[false]))).congr
    intro x
    rw [←List.map_eq_flatMap]
    simp [tally,mask,low_zero,List.replicate_succ']
  have z := (constant s [false]).both zs
  have keep := (constant s [true]).both (copy s)
  apply (choose test z keep).congr
  intro x
  have h : x.val.rows.head?=some (row0 x) := by
    conv_lhs => rw [head_shape x]
    rfl
  by_cases same:row0 x=∅ <;> simp [result,h,same,s]

private theorem empty :
    Prints (fun x : {x : BareRaw // x.rows.isEmpty=true}=>x.val.input) (fun x=>result x.val) := by
  let T:={x : BareRaw // x.rows.isEmpty=true}
  let s:=fun x : T=>x.val.input
  have n : Prints s (fun x=>tally x.val.vars) := fst_ _ _
  have zero := n.then_ (substitute (fun x : T=>tally x.val.vars) (fun _=>[false]))
  apply ((constant s [false]).both (zero.append (constant s [true]))).congr
  intro x
  have h := List.isEmpty_iff.mp x.prop
  rw [result,h]
  change pair [false] ((tally x.val.vars).flatMap (fun _=>[false])++[true])=_
  rw [mask_onehot,←List.map_eq_flatMap]
  simp [tally]

private theorem marker : Prints BareRaw.input (fun x=>x.rows.isEmpty::x.input) := by
  let s := BareRaw.input
  have raw : Prints s (fun x=>records x.rows) := snd_ _ _
  have flag : Prints s (fun x=>[x.rows.isEmpty]) := by
    apply (raw.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.rows with
    | nil=>rfl
    | cons a as=>
      change (if (Fields.unary (bits a).length ++ (bits a ++ records as)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact flag.append (copy s)

/-- Actual polynomial pre-Tanner gate with exact n+1-bit empty/false
counts, including n=0, and exact all-byte forwarding on the live route. -/
theorem actual : Nonempty (PolyRoutine BareRaw BareRaw.input result) := by
  obtain ⟨E⟩:=PolyRoutine.of_prints empty
  obtain ⟨N⟩:=PolyRoutine.of_prints nonempty
  exact PolyRoutine.of_marked (fun x : BareRaw=>x.rows.isEmpty) marker E N

theorem continue_positive (x : BareRaw) (h : Continue x) :
    0<x.vars ∧ 0<x.rows.length ∧ result x=pair [true] x.input := by
  obtain ⟨C,c,nonzero⟩:=h
  obtain ⟨j,_⟩:=Finset.nonempty_iff_ne_empty.mpr nonzero
  have small := j.isLt
  have n : 0<x.vars := by omega
  cases e:x.rows with
  | nil=>simp [e] at c
  | cons d ds=>
    exact ⟨n,by simp,by simp [result,c,nonzero]⟩

/-- A normalized formula sent down the live route has no empty clause. -/
theorem continue_no_empty (x : BareRaw) (h : Continue x)
    (anti : ∀ C∈x.rows,∀ D∈x.rows,¬D ⊂ C) :
    (∅ : Finset (Fin (2*x.vars)))∉x.rows := by
  obtain ⟨C,c,ne⟩:=h
  have atHead : C∈x.rows := by
    cases e:x.rows with
    | nil=>simp [e] at c
    | cons d ds=>
      have eq : C=d := by simpa [e] using c.symm
      simp [eq]
  intro m
  exact anti C atHead ∅ m (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,Ne.symm ne⟩)

/-- Semantic guard for any direct response. Both cases output the exact
count of the source CNF on its declared variable universe. -/
theorem direct_correct (x : BareRaw) (no : ¬Continue x) :
    result x=pair [false]
      (mask (x.vars+1) (weight (relabelRows x.rows) (fun _=>(1:ℕ)))) := by
  classical
  cases h:x.rows with
  | nil =>
    have f : relabelRows ([] : List (Finset (Fin (2*x.vars))))=(∅ : Form (Fin x.vars)) := by simp [relabelRows]
    have head_ : x.rows.head?=none := by simp [h]
    rw [result,head_,f,TotalStream.vacant_counts.1,Fintype.card_fin]
  | cons P tail =>
    have z : P=∅ := by
      by_contra p
      exact no ⟨P,by simp [h],p⟩
    have hit : (∅ : Finset (Fin (2*x.vars)))∈x.rows := by simp [h,z]
    have empty : (∅ : Cl (Fin x.vars))∈relabelRows x.rows := by
      have q := (relabel_mem x.rows (∅ : Finset (Fin (2*x.vars)))).mpr hit
      simpa [transportClause] using q
    have count : weight (relabelRows x.rows) (fun _=>(1:ℕ))=0 := by
      unfold weight
      apply Finset.sum_eq_zero
      intro a _
      have hn : ¬models (relabelRows x.rows) a := by
        intro yes
        simpa [sat] using yes _ empty
      rw [if_neg hn]
    have c : weight (relabelRows (P::tail)) (fun _=>(1:ℕ))=0 := by simpa only [h] using count
    rw [c]
    simp [result,h,z]

#print axioms direct_correct
#print axioms actual
#print axioms continue_positive
#print axioms continue_no_empty
end ETHSharpOuter.SparseDfs.Flower.LeafBypass
