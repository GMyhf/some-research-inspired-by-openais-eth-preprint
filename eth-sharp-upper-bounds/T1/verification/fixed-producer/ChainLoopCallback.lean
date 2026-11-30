import RaggedRecordReader

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open Paper7.ReductionLanguages hiding pair

theorem framed_uncons :
    Prints serial (fun xs=>pair (xs.headD []) (serial xs.tail)) := by
  apply ((copy serial).ifEmpty (constant serial (pair [] [])) (copy serial)).congr
  intro x
  cases x with
  | nil => rfl
  | cons w z =>
    rw [serial_cons]
    have len : (pair w (serial z)).length≠0 := by
      simp [pair,Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
        Paper7.CircuitLanguages.Fields.unary]
    exact if_neg len

structure ChainState where
  ext : List Word
  todo : List Word
  done_ : List Word

def ChainState.encode (s : ChainState) := pair (serial s.ext) (pair (serial s.todo) (serial s.done_))

def ChainState.emit (s : ChainState) : Word :=
  if s.todo=[] then serial s.ext else serial [s.ext.headD [],s.ext.tail.headD [],s.todo.headD []]

def ChainState.step (s : ChainState) : ChainState :=
  ⟨if s.todo=[] then [] else s.todo.headD [] :: s.ext.drop 2, s.todo.tail,
   s.done_++[s.emit]⟩

theorem already_counted_chain_step :
    Computes (fun s : ChainState=>false::s.encode)
      (fun s=>s.todo.isEmpty::s.step.encode) := by
  let src : ChainState → Word := fun s=>false::s.encode
  let root : Prints src ChainState.encode := dropOne (fun _=>false) _
  let t := root.second.first
  let e := root.first
  let stored := root.second.second
  let ef := e.then_ (framed_uncons.reindex ChainState.ext)
  let x := ef.first
  let y := (ef.second.then_ (framed_uncons.reindex (fun s : ChainState=>s.ext.tail))).first
  let rest := (ef.second.then_ (framed_uncons.reindex (fun s : ChainState=>s.ext.tail))).second
  let tf := t.then_ (framed_uncons.reindex ChainState.todo)
  let k := tf.first
  let kt := tf.second
  have zero_eq (s : ChainState) : (serial s.todo).length=0 ↔ s.todo=[] := by
    cases hs : s.todo with
    | nil => simp [serial,SharpUpper.Canonical.serial]
    | cons a z =>
      rw [serial_cons]
      have h : (pair a (serial z)).length≠0 := by
        simp [pair,Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
          Paper7.CircuitLanguages.Fields.unary]
      simp [h]
  let empty := constant src []
  have fresh : Prints src (fun s=>serial [s.ext.headD [],s.ext.tail.headD [],s.todo.headD []]) := by
    apply (x.both (y.both (k.both empty))).congr
    intro s
    rw [serial_cons,serial_cons,serial_cons]
    rfl
  have newrow : Prints src ChainState.emit := by
    apply (t.ifEmpty e fresh).congr
    intro s
    simp [ChainState.emit,zero_eq]
  have newExt : Prints src (fun s=>serial s.step.ext) := by
    apply (t.ifEmpty empty (k.both rest)).congr
    intro s
    by_cases h : s.todo=[]
    · rw [if_pos ((zero_eq s).mpr h)]
      simp [ChainState.step,h,serial,SharpUpper.Canonical.serial]
    · have hp : (serial s.todo).length≠0 := fun hz=>(h ((zero_eq s).mp hz))
      rw [if_neg hp]
      simp [ChainState.step,h,serial_cons,List.drop_add_one_eq_tail_drop]
  have acc : Prints src (fun s=>serial s.step.done_) := by
    apply (stored.append (newrow.both empty)).congr
    intro s
    change serial s.done_ ++ pair s.emit [] = serial (s.done_++[s.emit])
    simp [serial,SharpUpper.Canonical.serial,SharpUpper.Canonical.pair,SharpUpper.Canonical.unary,
      SharpUpper.Canonical.tally, pair,Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
      Paper7.CircuitLanguages.Fields.unary,List.append_assoc]
  have flag : Prints src (fun s=>[s.todo.isEmpty]) := by
    apply (t.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    by_cases h : s.todo=[]
    · rw [if_pos ((zero_eq s).mpr h),h]
      rfl
    · rw [if_neg (fun e=>(h ((zero_eq s).mp e)))]
      have empty_f : s.todo.isEmpty=false := by
        cases he : s.todo.isEmpty
        · rfl
        · exact False.elim (h (List.isEmpty_iff.mp he))
      rw [empty_f]
  exact (flag.append (newExt.both (kt.both acc))).computes

#print axioms framed_uncons
#print axioms already_counted_chain_step
end
end SharpETH.Fixed.Producer
