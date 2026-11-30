import Paper7.NativeValueFrameLookup
import Paper7.NativeValueProbeRowInput
import Paper7.NativeValueChoiceBudgets
import Paper7.NativeDfsComparedFields

/-! Every constructor here produces a fixed ordinary multitape transducer.
Its inputs are physical stacks of records, words, and binary input bits. -/
noncomputable section
namespace Paper7.WordClass.Physical

open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NormalBarrier.QuotientRecovery

attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

abbrev W := Files.Word
abbrev Num {α:Type} (s:α→W) (n:α→ℕ) := Prints s (fun a=>tally (n a))
abbrev Flag {α:Type} (s:α→W) (p:α→Bool) := Prints s (fun a=>[p a])
abbrev At {α:Type} (n:α→ℕ) := Σa,Fin (n a)
def indexed {α:Type} (src:α→W) (n:α→ℕ) (z:At n) := Files.pair (src z.1) (tally z.2.val)

theorem vector {α:Type} (src:α→W) (n:α→ℕ) (f:(a:α)→Fin (n a)→Bool)
    (size_:Num src n) (bit_:Flag (indexed src n) (fun p=>f p.1 p.2)) :
    Prints src (fun a=>List.ofFn (f a)) := by
  apply (ChoiceGrid.collect src n (fun a j=>[f a j]) size_ bit_).congr
  intro a
  rw [List.ofFn_eq_map,List.map_eq_flatMap]

theorem frame_count {α:Type} {src:α→W} {xs:α→List W} (raw:Prints src (fun a=>FoldFiles.frames (xs a))) :
    Num src (fun a=>(xs a).length) := raw.then_ (FrameLookup.length_.reindex xs)

theorem item {α:Type} {src:α→W} {xs:α→List W} (raw:Prints src (fun a=>FoldFiles.frames (xs a)))
    (k:(a:α)→Fin (xs a).length) (idx:Num src (fun a=>(k a).val)) :
    Prints src (fun a=>(xs a)[k a]) :=
  (raw.both idx).then_ (FrameLookup.item.reindex (fun a=>(⟨xs a,k a⟩ : FrameLookup.Lookup)))

theorem at_bit {α:Type} {src:α→W} {xs:α→W} {k:α→ℕ}
    (raw:Prints src xs) (idx:Num src k) : Flag src (fun a=>(xs a)[k a]?.getD false) := by
  have len:=raw.length_
  have test:=Capped.totalize (MainUniform.Numbers.lt_ idx.computes len.computes)
  apply chooseOn src _ (fun a=>decide (k a<(xs a).length)) test
  · let D:={a:α // decide (k a<(xs a).length)=true}
    let ix (p:D):Fin (xs p.1).length:=⟨k p.1,of_decide_eq_true p.property⟩
    let bits (p:D) (i:Fin (xs p.1).length) := (xs p.1)[i]
    have tape:Prints (src∘Subtype.val (p:=fun a=>decide (k a<(xs a).length)=true)) (fun p=>List.ofFn (bits p)) :=
      (raw.reindex Subtype.val).congr (fun p=>by simp [bits])
    apply (ProbeRow.bitAt _ _ bits ix tape (idx.reindex Subtype.val)).congr
    intro p
    simp [bits,ix,List.getElem?_eq_getElem (of_decide_eq_true p.property)]
  · apply (constant _ [false]).congr
    intro p
    have h:(xs p.1).length≤k p.1 := Nat.le_of_not_gt (of_decide_eq_false p.property)
    simp [List.getElem?_eq_none h]

def names (ls:List ℕ) := FoldFiles.frames (ls.map tally)

theorem names_length {α:Type} {src:α→W} {ls:α→List ℕ} (raw:Prints src (fun a=>names (ls a))) :
    Num src (fun a=>(ls a).length) :=
  (frame_count (xs:=fun a=>(ls a).map tally) raw).congr (by simp)

theorem name_at {α:Type} {src:α→W} {ls:α→List ℕ} (raw:Prints src (fun a=>names (ls a)))
    (k:(a:α)→Fin (ls a).length) (idx:Num src (fun a=>(k a).val)) : Num src (fun a=>(ls a)[k a]) := by
  let q (a:α):Fin ((ls a).map tally).length:=⟨(k a).val,by simp⟩
  exact (item (xs:=fun a=>(ls a).map tally) raw q idx).congr (fun a=>by simp [q])

theorem gather {α:Type} {src:α→W} {ls:α→List ℕ} {table:α→W}
    (pointers:Prints src (fun a=>names (ls a))) (bank:Prints src table) :
    Prints src (fun a=>(ls a).map (fun j=>(table a)[j]?.getD false)) := by
  let S:=indexed src (fun a=>(ls a).length)
  let old:Prints S (fun p=>src p.1):=(copy S).first
  let index:Num S (fun p=>p.2.val):=(copy S).second
  have which:=name_at (old.then_ (pointers.reindex Sigma.fst)) Sigma.snd index
  have hit:=at_bit (old.then_ (bank.reindex Sigma.fst)) which
  apply (vector src (fun a=>(ls a).length) (fun a j=>(table a)[(ls a)[j]]?.getD false)
    (names_length pointers) hit).congr
  intro a
  apply List.ext_getElem
  · simp
  · intro i h h';simp

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.gather
