import NativeModeUnadvised
import NativeModeDigits
import TrackWord
import NativeSharpAdapter
import Paper7.NativeDfsFileCallback


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal.CoeffSum
open Paper7 NativeBinary NativeDfsControl.Files
open PermissionCoordinateInput (words bytes field)
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SharpUpper.Canonical.Loop
open scoped BigOperators

theorem slice_view (xs : List Bool) (i p : Nat) (h : i+p≤xs.length) :
    (xs.drop i).take p=view (memory xs) i p := by
  let pre := xs.take i
  let mid := (xs.drop i).take p
  let post := (xs.drop i).drop p
  have l0 : pre.length=i := by simp [pre,min_eq_left (show i≤xs.length by omega)]
  have l1 : mid.length=p := by
    simp only [mid,List.length_take,List.length_drop]
    exact min_eq_left (by omega)
  have E : pre++(mid++post)=xs := by simp only [pre,mid,post,List.take_append_drop]
  have start : view (memory xs) 0 (pre++(mid++post)).length=pre++(mid++post) := by
    rw [E,memory_view]
  have next := (view_split (memory xs) 0 pre (mid++post) start).2
  rw [Nat.zero_add,l0] at next
  have end_ := (view_split (memory xs) i mid post next).1
  rw [l1] at end_
  exact end_.symm

structure Reply where
  p : Nat
  ell : Nat
  pos : 0<ell
  val : Nat→Coeff p

def Reply.word (a : Reply) := words a.p a.ell a.val

def Reply.file (a : Reply) := pair (tally a.p) (pair (tally a.ell) a.word)
def Reply.acc (a : Reply) (j : Nat) := ∑ u∈Finset.range j,a.val u
def Reply.state (a : Reply) (j : Nat) :=
  pair a.file (pair (tally j) (encode a.p (a.acc j)))

abbrev Position := Σ a : Reply,Fin a.ell

def sliceJob (s : Position) : Slice :=
  ⟨s.1.p*s.2.val,s.1.p,s.1.word⟩

theorem actual_coeff_slice (s : Position) :
    (sliceJob s).output = encode s.1.p (s.1.val s.2.val) := by
  have h : s.1.p*s.2.val+s.1.p≤s.1.word.length := by
    rw [Reply.word,bytes,←Nat.mul_succ,Nat.mul_comm s.1.ell]
    exact Nat.mul_le_mul_left _ s.2.isLt
  change (s.1.word.drop (s.1.p*s.2.val)).take s.1.p=_
  rw [slice_view _ _ _ h]
  have f := field s.1.p s.1.ell 0 s.2.val s.1.val (memory s.1.word) s.2.isLt
    (memory_view s.1.word)
  simpa only [Nat.zero_add] using f

def stepInput (s : Position) := false::s.1.state s.2.val

theorem actual_coeff_step :
    Prints stepInput
      (fun s=>decide (s.2.val+1=s.1.ell)::s.1.state (s.2.val+1)) := by
  let raw : Prints stepInput (fun s=>s.1.state s.2.val) := dropOne (fun _=>false) _
  let p := raw.first.first
  let j := raw.second.first
  let W := raw.first.second.second
  let vals := fun s : Position=>![s.1.p,s.2.val]
  have args (i : Fin 2) : Prints stepInput (fun s=>tally (vals s i)) := by
    fin_cases i
    · exact p
    · exact j
  let X := (Term.var 0 : Term 2).times (.var 1)
  have off : Prints stepInput (fun s=>tally (s.1.p*s.2.val)) := by
    apply (term stepInput (by decide:2≤252) vals args X).congr
    intro s
    simp [X,Term.times_value,Term.eval,vals]
  have slice := ((off.both (p.both W)).then_ (actual_slice.reindex sliceJob)).congr
    actual_coeff_slice
  let scal := fun s : Position=> (⟨s.1.p,s.1.acc s.2.val,s.1.val s.2.val⟩ : ActualTrack.Job)
  have sum_ : Prints stepInput (fun s : Position =>
      encode s.1.p (s.1.acc (s.2.val+1))) := by
    apply ((p.both (raw.second.second.append slice)).then_
      ((ActualTrack.prints_word_op false).reindex scal)).congr
    intro s
    change encode s.1.p (s.1.acc s.2.val+s.1.val s.2.val) =
      encode s.1.p (s.1.acc (s.2.val+1))
    rw [Reply.acc,Reply.acc,Finset.sum_range_succ]
  let rem := (raw.first.second.first.both j.successor).then_
    (difference (fun s : Position=>tally s.1.ell) (fun s=>tally (s.2.val+1)))
  have stop : Prints stepInput (fun s=>[decide (s.2.val+1=s.1.ell)]) := by
    apply (rem.ifEmpty (constant stepInput [true]) (constant stepInput [false])).congr
    intro s
    have hk := s.2.isLt
    have e : s.1.ell-(s.2.val+1)=0 ↔ s.2.val+1=s.1.ell := by omega
    by_cases h : s.2.val+1=s.1.ell <;> simp [tally,e,h]
  exact stop.append (raw.first.both (j.successor.both sum_))

theorem reply_state_length (a : Reply) (j : Nat) (hj : j≤a.ell) :
    (a.state j).length≤5*((a.state 0).length+1) := by
  simp only [Reply.state,Reply.file,NativeDfsLeaf.Product.pair_size,
    tally,List.length_replicate,encode_length] at *
  omega

/-- Fold the actual p-bit coefficient rows of one native Jet reply. All
terminal/current words have width p; stop depends on measured ell. -/
theorem actual_coeff_sum :
    Computes Reply.file (fun a=>encode a.p (a.acc a.ell)) := by
  have hb (a : Reply) (j : Nat) (h : j≤a.ell) :
      (a.state j).length≤5*((a.state 0).length+1)^1 := by
    simpa using reply_state_length a j h
  have count (a : Reply) : a.ell≤5*((a.state 0).length+1)^1 := by
    simp only [Reply.state,Reply.file,NativeDfsLeaf.Product.pair_size,
      tally,List.length_replicate,encode_length,pow_one]
    omega
  have run := computes_trajectory Reply.ell Reply.state Reply.pos count hb actual_coeff_step.computes
  let p := copy Reply.file
  have z : Prints Reply.file (fun a=>encode a.p (a.acc 0)) := by
    have q := p.first.then_ ((substitute tally (fun _=>[false])).reindex Reply.p)
    apply q.congr
    intro a
    simp only [Reply.acc,Finset.range_zero,Finset.sum_empty,NativeBinary.encode,ZMod.val_zero,
      NativeBinary.low_digits,tally]
    simp [← List.map_eq_flatMap]
  have before : Prints Reply.file (fun a=>a.state 0) := p.both ((constant _ []).both z)
  let post := (copy (fun a : Reply=>a.state a.ell)).second.second
  exact (before.computes.then_ run).then_ post.computes

#print axioms actual_coeff_step
#print axioms actual_coeff_sum
#print axioms slice_view
#print axioms actual_coeff_slice
end SharpETH.Compact.ModeTraversal.CoeffSum


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal.CoeffSum
open Paper7 NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages FiniteControl

/-- File continuation with a true polynomial ordinary postprocessor
rather than requiring a template-level Prints certificate. The callback's
charged time t and peak space W occur separately. -/
theorem measured_continuation {A : Type} {src request answer result : A→List Bool}
    (pre : Prints src request) (post : Computes (fun a=>pair (answer a) (src a)) result)
    (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ C e : Nat, ∀ a t W,
      NativeDfsControl.FileCall.Returns D o (Fields.word (request a)) (Fields.word (answer a)) t W →
      let P := C*((src a).length+(answer a).length+1)^e
      ∃ u≤P+t, NativeDfsControl.FileCall.Returns Z z (Fields.word (src a))
        (Fields.word (result a)) u (P+W) := by
  obtain ⟨B,b,Cb,eb,first⟩ := pre.returns
  obtain ⟨F,f,Cf,ef,last_⟩ := post
  have poly : PolyBound (fun n=>3*n+20+Cb*(n+1)^eb+Cf*(3*n+2)^ef+7*n) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,fee⟩ := poly
  refine ⟨NativeDfsControl.FileCall.continuation B b D o F,
    NativeDfsControl.FileCall.endPort B b D o F f,C,e,?_⟩
  intro a t W live
  let n := (src a).length+(answer a).length
  let P := C*(n+1)^e
  let Q := Cf*((pair (answer a) (src a)).length+1)^ef
  obtain ⟨u,hu,run1⟩ := first a
  obtain ⟨v,hv,run2⟩ := last_ a
  have lens : (pair (answer a) (src a)).length=2*(answer a).length+(src a).length+1 :=
    NativeDfsLeaf.Product.pair_size ..
  have hQ : Q≤Cf*(3*n+2)^ef := by
    unfold Q
    rw [lens]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _)
  have hU : u≤Cb*(n+1)^eb := hu.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _))
  have hn : (src a).length+(answer a).length=n := rfl
  have paid : 3*n+20+Cb*(n+1)^eb+Cf*(3*n+2)^ef+7*n≤P := fee n
  have post' : NativeDfsControl.FileCall.Returns F f
      (Fields.word (Counter.Tagged.pairWord (Fields.bits (Fields.word (answer a)))
        (Fields.bits (Fields.word (src a))))) (Fields.word (result a)) v Q := by
    simpa only [Fields.bits_word] using run2
  obtain ⟨z,hz,whole⟩ := NativeDfsControl.FileCall.resumed B b D o F f _ _ _ _ u t v u W Q
    run1 live post'
  refine ⟨z,?_ ,space_mono whole ?_⟩
  · change z≤P+t
    change v≤Q at hv
    change z≤3*(src a).length+5+u+t+v+(5*(answer a).length+2*(src a).length+6)+4 at hz
    omega
  · change max (max (3*(src a).length+5) (max u W)+
      (5*(answer a).length+2*(src a).length+6)) Q≤P+W
    omega

structure ReturnInput extends Reply where
  mode : List Bool

def ReturnInput.source (a : ReturnInput) :=
  pair (pair (tally a.p) (tally a.ell)) a.mode

def ReturnInput.output (a : ReturnInput) := encode a.p (a.acc a.ell)

/-- Actual coefficient folding on a native Jet reply, with measured p
and ell recovered from the retained literal source payload. -/
theorem readonly_reply_fold :
    Computes (fun a : ReturnInput=>pair a.word a.source) ReturnInput.output := by
  let s := fun a : ReturnInput=>pair a.word a.source
  let r := copy s
  have req : Prints s (Reply.file ∘ ReturnInput.toReply) :=
    r.second.first.first.both (r.second.first.second.both r.first)
  exact req.computes.then_ (actual_coeff_sum.reindex ReturnInput.toReply)

theorem measured_jet_scalar (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ C e : Nat, ∀ (a : ReturnInput) (t W : Nat),
      NativeDfsControl.FileCall.Returns D o (Fields.word a.source) (Fields.word a.word) t W →
      let P := C*(a.source.length+a.word.length+1)^e
      ∃ u≤P+t, NativeDfsControl.FileCall.Returns Z z (Fields.word a.source)
        (Fields.word a.output) u (P+W) :=
  measured_continuation (copy ReturnInput.source) readonly_reply_fold D o

#print axioms readonly_reply_fold
#print axioms measured_jet_scalar
end SharpETH.Compact.ModeTraversal.CoeffSum

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.T2ModeMachine
open Paper7 NativeDfsControl.Files NativeDfsActive NativeBinary
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata
open SharpETH.Compact.ModeTraversal.CoeffSum
open scoped BigOperators

def modeReply {c : Nat} (a : ActiveMode c) : ReturnInput :=
  ⟨⟨a.a.graph.p,a.a.graph.ell,Nat.succ_pos a.a.d,
      finiteReads a.a.graph.p a.a.graph.ell a.raw.job.original⟩,
    (NativeBucket.Width.RawMenu.modeJob ⟨a.a.m.a,a.a.m.d⟩).src⟩

/-- A single ordinary run for a frozen positive-wire native mode:
assemble the measured frame, obtain its actual full Jet reply, and fold
its coefficient rows before returning the p-bit result. In the T2
caller p is the retained n+1, rather than an advice parameter. -/
theorem frozen_one_mode_scalar (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d Q r : Nat,
      ∀ (a : ActiveMode c) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.a.graph.E+a.a.graph.ell+declarationSize a.a.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.a.graph+1)^b
      let G := C*(a.a.five_source.length+1)^d
      let H := Q*(a.a.five_source.length+(modeReply a).word.length+1)^r
      ∃ t : Nat,
        (t : ℝ) ≤ H+(G+1+(P : ℝ)*(((2^(L*k)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.a.graph.E (maximum a.a.graph))) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.a.five_source)
          (Fields.word (encode a.a.graph.p (∑ i ∈ Finset.range a.a.graph.ell,
              finiteReads a.a.graph.p a.a.graph.ell a.raw.job.original i))) t
          (H+max G (P+4096*U)) := by
  obtain ⟨D,o,A,e,K,B,b,C,d,run⟩ := measured_without_parameters c
  obtain ⟨Z,z,Q,r,read⟩ := measured_jet_scalar D o
  refine ⟨Z,z,A,e,K,B,b,C,d,Q,r,?_⟩
  intro a k L h
  dsimp only
  obtain ⟨t,ht,ret⟩ := run a k L h
  obtain ⟨u,hu,record⟩ := read (modeReply a) t _ ret
  refine ⟨u,?_,record⟩
  have hu' : (u : ℝ) ≤ (Q*((modeReply a).source.length+(modeReply a).word.length+1)^r : Nat)+t := by
    exact_mod_cast hu
  have fixed : (modeReply a).source=a.a.five_source := rfl
  rw [fixed] at hu'
  exact hu'.trans (add_le_add_left ht _)

#print axioms frozen_one_mode_scalar
end SharpETH.Compact.T2ModeMachine

