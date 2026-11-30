import HighBranchRowsStep
import CanonicalOccurrence
import Paper7.NativeDfsFileSplit
import Paper7.NativeDfsLeafMaskFile

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open SharpUpper.Canonical (encodeList serial)
open SharpUpper.Canonical.Physical.CPCursor (hitScan hitScan_exact)
open SharpETH.Compact
set_option autoImplicit false
set_option warningAsError true

def bitAt (w : Word) (i : ℕ) : Bool := (w.drop i).headD false

theorem bitAt_in (w : Word) (i : Fin w.length) : bitAt w i = w[i.val] := by
  rw [bitAt,List.drop_eq_getElem_cons i.isLt]
  rfl

theorem bitAt_out (w : Word) (i : ℕ) (h : w.length ≤ i) : bitAt w i = false := by
  rw [bitAt,List.drop_eq_nil_iff.mpr h]
  rfl

private theorem subTally {α : Type} {src : α→Word} {n m : α→ℕ}
    (p : Prints src (fun x=>tally (n x))) (q : Prints src (fun x=>tally (m x))) :
    Prints src (fun x=>tally (n x-m x)) := by
  apply ((p.both q).then_ (difference (fun x=>tally (n x)) (fun x=>tally (m x)))).congr
  intro x
  simp [tally]

private theorem smaller {α : Type} {src : α→Word} {n a : α→ℕ}
    (p : Prints src (fun x=>tally (n x))) (q : Prints src (fun x=>tally (a x))) :
    Prints src (fun x=>tally (min (n x) (a x))) := by
  apply (subTally q (subTally q p)).congr
  intro x
  congr 1
  by_cases h : n x ≤ a x
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (by omega)]; omega

theorem reads_bit : Prints (fun x : Word × ℕ=>pair x.1 (tally x.2))
    (fun x=>[bitAt x.1 x.2]) := by
  let src := fun x : Word × ℕ=>pair x.1 (tally x.2)
  let p := copy src
  let k := fun x : Word × ℕ=>min x.1.length x.2
  let pad := fun x : Word × ℕ=>x.1++[false]
  let tail := fun x : Word × ℕ=>(pad x).drop (k x)
  have kb : ∀ x, k x ≤ x.1.length := fun _=>Nat.min_le_left .. 
  have size : ∀ x, k x < (pad x).length := by
    intro x
    have h := kb x
    simp [pad]
    omega
  have start : Prints src (fun x=>pair (tally (k x)) (pad x)) :=
    (smaller p.first.length_ p.second).both
      (p.first.append (constant src [false]))
  have split : Prints (fun x=>pair (tally (k x)) (pad x))
      (fun x=>pair ((pad x).take (k x)) (tail x)) := by
    have e : ∀ x : Word × ℕ, (tally (k x)).length=((pad x).take (k x)).length := by
      intro x
      simp [tally,List.length_take,min_eq_left (Nat.le_of_lt (size x))]
    have same : (fun x : Word × ℕ=>pair (tally (k x)) ((pad x).take (k x)++tail x)) =
        (fun x=>pair (tally (k x)) (pad x)) := by
      funext x
      change pair _ ((pad x).take (k x)++(pad x).drop (k x)) = _
      rw [List.take_append_drop]
    rw [← same]
    exact splitAt_ (fun x=>(pad x).take (k x)) tail (fun x=>tally (k x)) e
  have val : ∀ x : Word × ℕ, tail x=bitAt x.1 x.2::(pad x).drop (k x+1) := by
    intro ⟨w,i⟩
    change (pad (w,i)).drop (k (w,i)) = _
    rw [List.drop_eq_getElem_cons (size (w,i))]
    congr 1
    by_cases hv : i < w.length
    · have hk : k (w,i)=i := Nat.min_eq_right (Nat.le_of_lt hv)
      rw [bitAt_in w ⟨i,hv⟩]
      simp only [pad,hk,List.getElem_append_left hv]
    · have h : w.length ≤ i := by omega
      have hk : k (w,i)=w.length := Nat.min_eq_left h
      rw [bitAt_out _ _ h]
      simp only [pad,hk,List.getElem_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
  have get : Prints tail (fun x : Word × ℕ=>[bitAt x.1 x.2]) := by
    rw [funext val]
    exact
      (Paper7.NativeDfsLeaf.MaskFile.takeBit (fun x : Word × ℕ=>bitAt x.1 x.2)
        (fun x=>(pad x).drop (k x+1)))
  exact ((start.then_ split).second).then_ get

def scopesFile (words : List Word) := encodeList id words
def degree (words : List Word) (v : ℕ) := (words.map (fun w=>bitAt w v)).countP id

theorem degree_at :
    Computes (fun p : List Word × ℕ=>pair (scopesFile p.1) (tally p.2))
      (fun p=>tally (degree p.1 p.2)) := by
  let source := fun p : List Word × ℕ=>pair (scopesFile p.1) (tally p.2)
  let point := fun p : Word × Word=>[bitAt p.2 p.1.length]
  have value : Computes (fun p : Word × Word=>pair p.1 p.2) point := by
    let s := copy (fun p : Word × Word=>pair p.1 p.2)
    exact (s.second.both s.first.length_).computes.then_
      (reads_bit.reindex (fun p : Word × Word=>(p.2,p.1.length))).computes
  let f := fun p : List Word × ℕ=>(tally p.2,p.1)
  let flags := fun p : List Word × ℕ=>p.1.map (fun w=>bitAt w p.2)
  have body : Computes source (fun p=>serial ((flags p).map (fun b=>[b]))) := by
    let s := copy source
    have swap : Computes source (fun p=>pair (tally p.2) (scopesFile p.1)) :=
      (s.second.both s.first).computes
    apply (swap.then_ ((SharpUpper.Canonical.Loop.computes_context_map [] id
      (fun c w=>point (c,w)) value).reindex f)).congr
    intro p
    simp [flags,f,point,tally,List.map_map,Function.comp_def]
  let framed := fun p : List Word × ℕ=>serial ((flags p).map (fun b=>[b]))
  apply (body.then_ ((hitScan.prints.reindex framed).congr (fun p=>hitScan_exact (flags p))).computes).congr
  intro p
  simp [flags,degree,SharpUpper.Canonical.tally,tally,List.countP_eq_length_filter]

#print axioms reads_bit
#print axioms degree_at
end SharpETH.HighLaunch
