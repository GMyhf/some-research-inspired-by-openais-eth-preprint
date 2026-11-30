import Paper7.CircuitOracleCountDriver

/-! Starting from one original raw input, the same finite controller
visits every index down to zero, accumulates all oracle responses on
one physical tape, halts, and produces the original integer count. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountDriver
open Streams

def stack (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) :=
  (List.range j).map (fun i=>A (address m x i))

theorem traversed (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (out : Word) (e : ℕ)
    (reach : (machine m).execute A 0 ((machine m).initial x) e=active x ((CountBank.start x.1 j).atPC (beginPC m)) out) :
    ∃t≤spent m x (j+1),(machine m).execute A e (active x ((CountBank.start x.1 j).atPC (beginPC m)) out) t=
      active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (j+1)++out) := by
  let R := machine m
  induction j generalizing e out with
  | zero=>
    obtain ⟨v,le,run⟩ := reached m x A 0 out e reach
    refine ⟨v,by simp [spent];omega,?_⟩
    exact run
  | succ j ih=>
    let b := A (address m x (j+1))
    let S := active x ((CountBank.start x.1 (j+1)).atPC (beginPC m)) out
    let Z := active x ((CountBank.start x.1 (j+1)).atPC (endPC m)) (b::out)
    let N := active x ((CountBank.start x.1 j).atPC (beginPC m)) (b::out)
    obtain ⟨v,price,call⟩ := reached m x A (j+1) out e reach
    have hop : R.execute A e S (v+1)=N := by
      rw [Machine.execute_add]
      apply (congrArg (fun a=>R.execute A (e+v) a 1) call).trans
      exact decreases m x j (b::out) A (e+v)
    have source : R.execute A 0 (R.initial x) (e+(v+1))=N := by
      rw [Machine.execute_add,reach,Nat.zero_add];exact hop
    obtain ⟨u,rest,tail⟩ := ih (b::out) (e+(v+1)) source
    refine ⟨(v+1)+u,by change v+1+u ≤ issue m x (j+1)+1+spent m x (j+1);omega,?_⟩
    rw [Machine.execute_add]
    apply (congrArg (fun a=>R.execute A (e+(v+1)) a u) hop).trans
    have list : stack m x A (j+1)++b::out=stack m x A (j+1+1)++out := by
      have upper : stack m x A (j+1+1)=stack m x A (j+1)++[b] := by simp only [stack,List.range_succ,List.map_append,List.map_cons,List.map_nil,b]
      rw [upper,List.append_assoc];rfl
    exact tail.trans (congrArg (fun o=>active x ((CountBank.start x.1 0).atPC (endPC m)) o) list)

def fee (m : Pr) (x : ReductionLanguages.Input) := let k := m.2.2.2
  (2*x.1+1+1+CountBank.feeInit x.1 k+2)+spent m x (Payload.clock m x.1+1)

theorem actual (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) :
    let R := machine m
    let T := Payload.clock m x.1
    ∃t≤fee m x,let C := R.execute A 0 (R.initial x) t
      R.command C=.halt ∧ C=active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (T+1)) := by
  let T := Payload.clock m x.1
  obtain ⟨e,bound,ready⟩ := CountController.start (I m) (W m) 10 (init_local m) x A (CountBank.start x.1 T) _
    (CountBank.prepared m.2.2.2 x A)
  obtain ⟨u,price,end_⟩ := traversed m x A T [] e ready
  rw [List.append_nil] at end_
  have path : (machine m).execute A 0 ((machine m).initial x) (e+u)=active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (T+1)) := by
    rw [Machine.execute_add,Nat.zero_add]
    exact (congrArg (fun a=>(machine m).execute A e a u) ready).trans end_
  exact ⟨e+u,by exact Nat.add_le_add bound price,path ▸ stopped m x _,path⟩

theorem stack_eq (m : Pr) (x : ReductionLanguages.Input) (r : Raw→Bool) (j : ℕ) :
    let g := SquareMachine.growth
    let A := (Payload.scheme g).oracle r
    let v := m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)
    (stack m x A j).reverse=BinaryCounter.serial v j := by
  let A := (Payload.scheme SquareMachine.growth).oracle r
  let v := m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)
  have answer (i : ℕ) : A (address m x i)=v.testBit i := by
    have w : Fields.word (sourceWord x)=x := Fields.word_bits x
    simpa only [w,show (sourceWord x).length=x.1 by simp [sourceWord]] using Payload.original SquareMachine.growth r m (some i) (sourceWord x)
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (stack m x A (j+1)).reverse=v.testBit j::BinaryCounter.serial v j
    rw [show stack m x A (j+1)=stack m x A j++[A (address m x j)] by simp [stack,List.range_succ],List.reverse_append,answer,←ih]
    rfl

theorem complete (m : Pr) (r : Raw→Bool) (x : ReductionLanguages.Input) :
    let A := (Payload.scheme SquareMachine.growth).oracle r
    let T := Payload.clock m x.1
    let v := m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
    let R := machine m
    ∃t≤fee m x,let C := R.execute A 0 (R.initial x) t
      R.command C=.halt ∧ C.head (Fin.last _)=T+1 ∧
      CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>C.tape (Fin.last _) (i.val:ℤ) 0))=some (v,[]) ∧
      (∀i : Fin (T+1),C.tape (Fin.last _) (i.val:ℤ) 1=true) ∧ C.tape (Fin.last _) ((T+1:ℕ):ℤ) 1=false := by
  let A := (Payload.scheme SquareMachine.growth).oracle r
  let T := Payload.clock m x.1
  let v := m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
  let w := stack m x A (T+1)
  obtain ⟨t,le,stopped,path⟩ := actual m x A
  have size : w.length=T+1 := by simp [w,stack]
  have word : w.reverse=BinaryCounter.serial v (T+1) := stack_eq m x r (T+1)
  have cap : v<2^(T+1) := by have h : v≤2^T := m.2.2.1.count_bound ..;rw [pow_succ];have h' := Nat.two_pow_pos T;omega
  have chosen : List.ofFn (fun i : Fin (T+1)=>outTape w (i.val:ℤ) 0)=w.reverse := by
    simpa only [size] using reverse_output w
  refine ⟨t,le,stopped,?_,?_,?_,?_⟩
  all_goals rw [path]
  · change extend _ (w.length:ℤ) (Fin.last _)=_
    rw [outside,size];simp [T]
  · change CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>extend _ (outTape w) (Fin.last _) (i.val:ℤ) 0))=_
    simp only [outside,chosen,word,BinaryCounter.field v (T+1) cap]
    simpa using CircuitEncoding.Code.read_field (T+1) v cap []
  · intro i
    change extend _ (outTape w) (Fin.last _) (i.val:ℤ) 1=true
    rw [outside];exact present w ⟨i.val,by simpa only [size] using i.isLt⟩
  · change extend _ (outTape w) (Fin.last _) ((T+1:ℕ):ℤ) 1=false
    rw [outside];exact blank w _ (by rw [size]) _

end Paper7.CircuitLanguages.Relativized.Counter.CountDriver
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountDriver.actual
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountDriver.complete
