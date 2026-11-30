import Paper7.NativeUniversalLegalityBooleanFile
import Paper7.NativeScheduleMembershipLowFile

/-! Two real assignments occupy consecutive bounded portions of one
ordinary NP witness. Their public width is obtained from the port mask,
and the DAG file is shared by the two evaluations. -/
noncomputable section
namespace Paper7.NativeScheduleMembership.Physical
open NativeRecognition CircuitLanguages CircuitLanguages.Preparation NativeBoolean
open NativeDfsControl NativeDfsControl.Files

structure Question where
  n : ℕ
  ops : List Op
  valid : Valid (Evaluation.base n) ops
  visible : Fin n→Bool

def Question.desc (q : Question) := Evaluation.oneBit q.n q.ops
def Question.mask (q : Question) := List.ofFn q.visible
def Question.file (q : Question) := pair q.mask (CircuitFile q.desc)
def Question.depends (q : Question) := ∀x y : Fin q.n→Bool,allowed q.visible x y →
    CountCompiler.BooleanDAG.eval q.n q.ops x=CountCompiler.BooleanDAG.eval q.n q.ops y
def cap (q : Question) := 2*((q.file.length+1)^1)
theorem enough (q : Question) : q.n+q.n≤cap q := by
  have : q.mask.length=q.n := List.length_ofFn
  change q.n+q.n≤2*((((Fields.unary q.mask.length++(q.mask++CircuitFile q.desc)).length+1)^1))
  simp only [List.length_append,pow_one];omega

abbrev Candidate := Witness Question.file 2 1
def line (u : Candidate) := List.ofFn u.2
def start (n : ℕ) (side : Bool) := if side then n else 0
def probe (u : Candidate) (side : Bool) (i : Fin u.1.n) := u.2 ⟨start u.1.n side+i.val,by
  have large := enough u.1
  change _<cap u.1
  have := i.isLt
  cases side <;> simp only [start,Bool.false_eq_true,if_false,if_true] <;>omega⟩

theorem slice (u : Candidate) (side : Bool) :
    List.ofFn (probe u side)=((line u).drop (start u.1.n side)).take u.1.n := by
  have enough_ := enough u.1
  have fit : start u.1.n side+u.1.n≤cap u.1 := by cases side <;> simp [start] <;>omega
  have len : (line u).length=cap u.1 := List.length_ofFn
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,List.length_drop,len];omega
  · intro j hl hr
    simp only [List.getElem_ofFn,List.getElem_take,List.getElem_drop,line,probe]

def packTwo (q : Question) (x y : Fin q.n→Bool) (j : Fin (cap q)) : Bool :=
  if h : j.val<q.n then x ⟨j.val,h⟩ else if h : j.val<q.n+q.n then y ⟨j.val-q.n,by omega⟩ else false

theorem first_probe (q : Question) (x y : Fin q.n→Bool) :
    probe ⟨q,packTwo q x y⟩ false=x := by
  funext i
  simp [probe,start,packTwo,i.isLt]

theorem second_probe (q : Question) (x y : Fin q.n→Bool) :
    probe ⟨q,packTwo q x y⟩ true=y := by
  funext i
  have enough_ : i.val<q.n := i.isLt
  simp [probe,start,packTwo,show ¬q.n+i.val<q.n by omega,show q.n+i.val<q.n+q.n by omega]

theorem measured_prefix {α : Type} {src marker bytes : α→Files.Word}
    (p : Prints src marker) (q : Prints src bytes) (fits : ∀a,(marker a).length≤(bytes a).length) :
    Prints src (fun a=>(bytes a).take (marker a).length) ∧
    Prints src (fun a=>(bytes a).drop (marker a).length) := by
  let fr := fun a=>(bytes a).take (marker a).length
  let tl := fun a=>(bytes a).drop (marker a).length
  have chunk : Prints src (fun a=>pair (marker a) (fr a++tl a)) :=
    (p.both q).congr (fun a=>by rw [show fr a++tl a=bytes a from List.take_append_drop ..])
  have done_ := chunk.then_ (splitAt_ fr tl marker (fun a=>by simp [fr,List.length_take, fits a]))
  exact ⟨done_.first,done_.second⟩

def querySource := @witnessFile Question Question.file 2 1

def given (u : Candidate) (side : Bool) : BoolJob :=
  ⟨u.1.n,u.1.ops,u.1.valid,probe u side⟩

theorem assignments (side : Bool) : Prints querySource (fun u=>List.ofFn (probe u side)) := by
  let src := querySource
  let mask := fun u : Candidate=>u.1.mask
  let dag := fun u : Candidate=>CircuitFile u.1.desc
  have zones : Prints src mask := ((copy src).first).first
  have raw : Prints src line := (copy src).second
  have len (a : Candidate) : (line a).length=cap a.1 := List.length_ofFn
  have ml (a : Candidate) : (mask a).length=a.1.n := List.length_ofFn
  have init := measured_prefix zones raw (fun a=>by rw [ml,len];have := enough a.1;omega)
  cases side with
  | false=>apply init.1.congr;intro u;rw [slice,ml];simp [start]
  | true=>
    have next := measured_prefix zones init.2 (fun a=>by
      simp only [List.length_drop,len,ml];have := enough a.1;omega)
    apply next.1.congr;intro u;rw [slice,ml];simp [start]

theorem measured_value (side : Bool) : Prints querySource (fun u=>[(given u side).result]) := by
  let src := querySource
  have dag : Prints src (fun u=>CircuitFile u.1.desc) := (copy src).first.second
  exact (dag.both (assignments side)).then_ (evaluated_file.reindex (fun u=>given u side))

end Paper7.NativeScheduleMembership.Physical
